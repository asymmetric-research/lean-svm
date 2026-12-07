import Svm.Proof.Admission

/-!
# What transaction execution establishes

The outcome constructor describes the effects. These lemmas tie the
admission, fee payment and instruction effects it carries to the bank
and transaction that produced it.
-/

namespace Svm

/-- The actual instruction loop, parameterized by the fee payer's balance
after admission. All other starting accounts come directly from the bank. -/
def Admitted.execution (a : Admitted) (bank : Bank) (tx : Txn) (feePayerLamports : Nat) :=
  let start := a.instructionContext tx feePayerLamports
  runInstructions (a.executionEnv bank start.accounts) tx a.writable start a.budget.unitLimit 0 tx.instrs.size

/-- Fee-payer balance used to prepare the instruction table if the
transaction succeeds. Computing it does not execute any instructions. -/
abbrev Admitted.feeBalance (a : Admitted) (bank : Bank) (tx : Txn) : Except TxnError Nat :=
  validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
    (min (tx.signatureFee + a.budget.priorityFee) (2^64-1))

/-- Facts about a successful transaction that the runtime supplies to a program proof. -/
structure Admitted.Successful (a : Admitted) (bank : Bank) (tx : Txn) (o : TxnOutcome) : Prop where
  keys : o.keys = a.keys
  writable : o.writable = a.writable
  paid : a.feeBalance bank tx = .ok o.feePayerLamports
  after : o.after = (a.execution bank tx o.feePayerLamports).txn.accounts
  units : o.computeUnitsLeft = (a.execution bank tx o.feePayerLamports).cuLeft
  checked : checkAfter bank a.rent a.keys a.writable a.before o.after o.feePayerLamports = .ok ()
  noInstructionError : (a.execution bank tx o.feePayerLamports).status = .ok ()

/-- The payload comes from this admission and this fee-payer check. -/
structure PaidTxn.Valid (p : PaidTxn) (bank : Bank) (tx : Txn) (a : Admitted) : Prop where
  admission : p.admitted = a
  signatureFee : p.signatureFee = tx.signatureFee
  balance : a.feeBalance bank tx = .ok p.feePayerLamports

/-- Facts about the inputs and checks that produced each payload. -/
def Admitted.Produced (a : Admitted) (bank : Bank) (tx : Txn) (o : TxnOutcome) : Prop :=
  match o with
  | .rejected _ => True
  | .noop a' _ => a' = a ∧ a.nonce = none
  | .feesOnly p .. => p.Valid bank tx a
  | .executed r err => r.toPaidTxn.Valid bank tx a ∧ (err = none → a.Successful bank tx o)

theorem executeAdmitted_produced {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    (run : executeAdmitted bank tx a = .ok o) : a.Produced bank tx o := by
  unfold executeAdmitted at run
  dsimp only at run
  split at run
  · split at run <;> cases run
    · rename_i hc
      exact ⟨rfl, Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp hc).2⟩
    · trivial
  · rename_i balance valid
    have pay : (⟨a, tx.signatureFee, balance⟩ : PaidTxn).Valid bank tx a := by
      refine ⟨rfl, rfl, ?_⟩
      split at valid <;> first | exact valid | contradiction
    split at run
    · cases run; exact pay
    · split at run
      · contradiction
      · cases run; exact ⟨pay, by intro h; contradiction⟩
      · rename_i completed
        split at run
        · cases run; exact ⟨pay, by intro h; contradiction⟩
        · rename_i checked
          cases run
          exact ⟨pay, fun _ => ⟨rfl, rfl, pay.balance, rfl, rfl, checked, completed⟩⟩

/-- The admitted transaction and the included outcome returned for it. -/
structure Admitted.Included (bank : Bank) (tx : Txn) (a : Admitted) (o : TxnOutcome) : Prop where
  admitted : admitTxn bank tx = .ok a
  notRejected : o.stage ≠ .rejected
  run : executeAdmitted bank tx a = .ok o

theorem executeTxn_included {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    (ha : admitTxn bank tx = .ok a) (run : executeTxn bank tx = .ok o) (hs : o.stage ≠ .rejected) :
    a.Included bank tx o := by
  simp only [executeTxn, ha] at run
  split at run
  · cases run; exact absurd rfl hs
  · exact ⟨ha, hs, run⟩

theorem executeTxn_admitted {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (run : executeTxn bank tx = .ok o) (hs : o.stage ≠ .rejected) :
    ∃ a : Admitted, a.Included bank tx o := by
  cases ha : admitTxn bank tx with
  | error e => rw [executeTxn, ha] at run; cases run; exact absurd rfl hs
  | ok a => exact ⟨a, executeTxn_included ha run hs⟩

namespace Admitted.Included
variable {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}

theorem facts (h : a.Included bank tx o) : a.Facts bank tx := admitTxn_facts h.admitted

theorem produced (h : a.Included bank tx o) : a.Produced bank tx o := executeAdmitted_produced h.run

theorem context (h : a.Included bank tx o) : o.admitted? = some a := by
  have f := h.produced
  cases o with
  | rejected => exact absurd rfl h.notRejected
  | noop => exact congrArg some f.1
  | feesOnly => exact congrArg some f.admission
  | executed => exact congrArg some f.1.admission

theorem noop_nonce (h : a.Included bank tx o) (hs : o.stage = .noop) : a.nonce = none := by
  have f := h.produced
  cases o <;> first | contradiction | exact f.2

theorem keys (h : a.Included bank tx o) : o.keys = a.keys := by simp [TxnOutcome.keys, h.context]
theorem before (h : a.Included bank tx o) : o.before = a.before := by simp [TxnOutcome.before, h.context]
theorem writable (h : a.Included bank tx o) : o.writable = a.writable := by simp [TxnOutcome.writable, h.context]
theorem nonce (h : a.Included bank tx o) : o.nonce = a.nonce := by simp [TxnOutcome.nonce, h.context]

theorem paid (h : a.Included bank tx o) (charged : o.stage = .feesOnly ∨ o.stage = .executed) :
    a.feeBalance bank tx = .ok o.feePayerLamports ∧
    o.signatureFee = tx.signatureFee ∧ o.priorityFee = a.budget.priorityFee := by
  have f := h.produced
  cases o with
  | rejected | noop => simp [TxnOutcome.stage] at charged
  | feesOnly p _ _ => exact ⟨f.balance, f.signatureFee, congrArg (·.budget.priorityFee) f.admission⟩
  | executed r _ => exact ⟨f.1.balance, f.1.signatureFee, congrArg (·.budget.priorityFee) f.1.admission⟩

theorem success (h : a.Included bank tx o) (ok : o.error = none) : a.Successful bank tx o := by
  have f := h.produced
  cases o <;> first | contradiction | exact f.2 ok

end Admitted.Included

theorem TxnOutcome.executed_of_error_none {o : TxnOutcome} (ok : o.error = none) : o.stage = .executed := by
  cases o <;> first | rfl | contradiction

/-- An outcome without error carries the admission and effects of a successful run. -/
theorem executeTxn_success {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (run : executeTxn bank tx = .ok o) (ok : o.error = none) :
    ∃ a, admitTxn bank tx = .ok a ∧ a.Successful bank tx o := by
  have stage := TxnOutcome.executed_of_error_none ok
  obtain ⟨a, inc⟩ := executeTxn_admitted run (by simp [stage])
  exact ⟨a, inc.admitted, inc.success ok⟩

end Svm
