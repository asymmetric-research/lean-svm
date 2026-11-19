import Svm.Proof.Admission

/-!
# What `executeTxn` returns

`executeTxn` rejects a transaction, or returns what `executeAdmitted` made
of it, with the keys, accounts and nonce that admission established.
`Admitted.Included bank tx a o` says that `o` is such an outcome, for the
transaction admitted as `a`; its lemmas give the fields of `o` by name
(`h.keys`, `h.stage`, `h.writable`, ...).

`executeTxn_included` gives it from the admission, `executeTxn_admitted`
from the outcome alone.  `Included.ending` says how the transaction
ended (`Admitted.Ending`): included without effect, or with the fee paid
(`Admitted.Paid`) and then failed or succeeded (`Admitted.Result`).
-/

namespace Svm

/-- `o` is what `executeTxn` returns for a transaction admitted as `a` that
it did not reject: `executeAdmitted`'s outcome, with admission's keys,
accounts and nonce. -/
structure Admitted.Included (bank : Bank) (tx : Txn) (a : Admitted) (o : TxnOutcome) : Prop where
  admitted : admitTxn bank tx = .ok a
  notRejected : o.stage ≠ .rejected
  eq : o = { executeAdmitted bank tx a with keys := a.keys, before := a.before, nonce := a.nonce }

/-- `executeAdmitted` keeps the writability admission recorded. -/
private theorem executeAdmitted_writable (bank : Bank) (tx : Txn) (a : Admitted)
    (hbase : a.base = { stage := .rejected, keys := a.keys, writable := a.writable, before := a.before
                        budget := a.budget, computeUnitsLeft := a.budget.unitLimit }) :
    (executeAdmitted bank tx a).writable = a.writable := by
  unfold executeAdmitted
  simp only []
  repeat' split
  all_goals simp [hbase]

theorem executeTxn_included {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    (ha : admitTxn bank tx = .ok a) (ho : executeTxn bank tx = o) (hs : o.stage ≠ .rejected) :
    a.Included bank tx o := by
  refine ⟨ha, hs, ?_⟩
  subst ho
  unfold executeTxn at hs ⊢
  simp only [ha] at hs ⊢
  split at hs
  · simp at hs
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ite_false] at hs ⊢
    simp [hs]

/-- A transaction `executeTxn` did not reject was admitted. -/
theorem executeTxn_admitted {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (ho : executeTxn bank tx = o) (hs : o.stage ≠ .rejected) :
    ∃ a : Admitted, a.Included bank tx o := by
  cases ha : admitTxn bank tx with
  | error e =>
    unfold executeTxn at ho
    simp only [ha] at ho
    subst ho
    simp at hs
  | ok a => exact ⟨a, executeTxn_included ha ho hs⟩

namespace Admitted.Included
variable {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}

theorem facts (h : a.Included bank tx o) : a.Facts bank tx := admitTxn_facts h.admitted

theorem keys (h : a.Included bank tx o) : o.keys = a.keys := by rw [h.eq]

theorem before (h : a.Included bank tx o) : o.before = a.before := by rw [h.eq]

theorem nonce (h : a.Included bank tx o) : o.nonce = a.nonce := by rw [h.eq]

theorem writable (h : a.Included bank tx o) : o.writable = a.writable := by
  rw [h.eq]; exact executeAdmitted_writable bank tx a h.facts.base

theorem stage (h : a.Included bank tx o) : o.stage = (executeAdmitted bank tx a).stage := by rw [h.eq]

theorem error (h : a.Included bank tx o) : o.error = (executeAdmitted bank tx a).error := by rw [h.eq]

theorem after (h : a.Included bank tx o) : o.after = (executeAdmitted bank tx a).after := by rw [h.eq]

theorem signatureFee (h : a.Included bank tx o) :
    o.signatureFee = (executeAdmitted bank tx a).signatureFee := by rw [h.eq]

theorem priorityFee (h : a.Included bank tx o) :
    o.priorityFee = (executeAdmitted bank tx a).priorityFee := by rw [h.eq]

theorem feePayerLamports (h : a.Included bank tx o) :
    o.feePayerLamports = (executeAdmitted bank tx a).feePayerLamports := by rw [h.eq]

theorem computeUnitsLeft (h : a.Included bank tx o) :
    o.computeUnitsLeft = (executeAdmitted bank tx a).computeUnitsLeft := by rw [h.eq]

theorem unmodelled (h : a.Included bank tx o) : o.unmodelled = (executeAdmitted bank tx a).unmodelled := by
  rw [h.eq]

end Admitted.Included

/-! ## How an included transaction ended -/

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

/-- The fee payer paid the fee, which left it `l` lamports. -/
structure Admitted.Paid (bank : Bank) (tx : Txn) (a : Admitted) (o : TxnOutcome) (l : Nat) : Prop where
  valid : a.feeBalance bank tx = .ok l
  feePayerLamports : o.feePayerLamports = l
  signatureFee : o.signatureFee = tx.signatureFee
  priorityFee : o.priorityFee = a.budget.priorityFee

/-- The outcome's accounts, compute units and modelling gaps are what the
instruction loop returned when it started with the fee payer at `l`
lamports, and no instruction failed. -/
structure Admitted.Ran (bank : Bank) (tx : Txn) (a : Admitted) (o : TxnOutcome) (l : Nat) : Prop where
  after : o.after = (a.execution bank tx l).1.accounts
  units : o.computeUnitsLeft = (a.execution bank tx l).2.1
  modeled : o.unmodelled = (a.execution bank tx l).2.2.2
  noInstructionError : (a.execution bank tx l).2.2.1 = none

/-- After paying the fee, leaving the fee payer `l` lamports, the
transaction failed (in loading, in running, or in the checks after) or
succeeded. -/
inductive Admitted.Result (bank : Bank) (tx : Txn) (a : Admitted) (o : TxnOutcome) (l : Nat) : Prop
  | failed (stage : o.stage = .feesOnly ∨ o.stage = .executed) (error : o.error.isNone = false)
  | succeeded (stage : o.stage = .executed) (error : o.error = none)
      (checked : checkAfter bank a.rent a.keys a.writable a.before o.after l = .ok ())
      (ran : a.Ran bank tx o l)

/-- How an included transaction ended: without effect and without fee
(the fee payer could not pay, under `relax_fee_payer_constraint`), or with
the fee paid and a result. -/
inductive Admitted.Ending (bank : Bank) (tx : Txn) (a : Admitted) (o : TxnOutcome) : Prop
  | noop (stage : o.stage = .noop) (error : o.error.isNone = false) (signatureFee : o.signatureFee = 0)
      (priorityFee : o.priorityFee = 0)
  | paid (l : Nat) (paid : a.Paid bank tx o l) (result : a.Result bank tx o l)

/-- The outcomes of an admitted transaction: rejected; included without
effect and without fee; or the fee payer paid the fee, and then the
transaction either failed or passed the balance check. -/
private theorem executeAdmitted_cases (bank : Bank) (tx : Txn) (a : Admitted)
    (hbase : a.base = { stage := .rejected, keys := a.keys, writable := a.writable, before := a.before
                        budget := a.budget, computeUnitsLeft := a.budget.unitLimit }) :
    ((executeAdmitted bank tx a).stage = .rejected ∧ (executeAdmitted bank tx a).error.isNone = false) ∨
    ((executeAdmitted bank tx a).stage = .noop ∧ (executeAdmitted bank tx a).error.isNone = false ∧
      (executeAdmitted bank tx a).signatureFee = 0 ∧ (executeAdmitted bank tx a).priorityFee = 0) ∨
    (∃ l, validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
            (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1)) = .ok l ∧
      (executeAdmitted bank tx a).feePayerLamports = l ∧
      (executeAdmitted bank tx a).signatureFee = tx.signatureFee ∧
      (executeAdmitted bank tx a).priorityFee = a.budget.priorityFee ∧
      ((((executeAdmitted bank tx a).stage = .feesOnly ∨ (executeAdmitted bank tx a).stage = .executed) ∧
          (executeAdmitted bank tx a).error.isNone = false) ∨
       ((executeAdmitted bank tx a).stage = .executed ∧ (executeAdmitted bank tx a).error = none ∧
          checkAfter bank a.rent a.keys a.writable a.before (executeAdmitted bank tx a).after l = .ok () ∧
          a.Ran bank tx (executeAdmitted bank tx a) l))) := by
  unfold executeAdmitted
  simp only []
  split
  · -- The fee payer cannot pay.
    split
    · right; left; simp [hbase]
    · left; simp [hbase]
  · rename_i l hval
    have hval' : validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
        (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1)) = .ok l := by
      split at hval
      · exact hval
      · simp at hval
    right; right
    refine ⟨l, hval', ?_⟩
    split
    · exact ⟨rfl, rfl, rfl, Or.inl ⟨Or.inl rfl, rfl⟩⟩
    · split
      · exact ⟨rfl, rfl, rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩
      · rename_i hnone
        split
        · exact ⟨rfl, rfl, rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩
        · rename_i hchk
          exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, by simp [hbase], hchk, rfl, rfl, rfl, hnone⟩⟩

theorem Admitted.Included.ending {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    (h : a.Included bank tx o) : a.Ending bank tx o := by
  rcases executeAdmitted_cases bank tx a h.facts.base with
    ⟨hrej, -⟩ | ⟨hnoop, herr, hz1, hz2⟩ | ⟨l, hval, hl, hsf, hpf, ⟨hst, herr⟩ | ⟨hst, herr, hchk, hran⟩⟩
  · exact absurd (h.stage.trans hrej) h.notRejected
  · exact .noop (h.stage.trans hnoop) (by rw [h.error]; exact herr) (h.signatureFee.trans hz1)
      (h.priorityFee.trans hz2)
  all_goals
    have paid : a.Paid bank tx o l :=
      ⟨hval, h.feePayerLamports.trans hl, h.signatureFee.trans hsf, h.priorityFee.trans hpf⟩
    refine .paid l paid ?_
  · exact .failed (by rw [h.stage]; exact hst) (by rw [h.error]; exact herr)
  · exact .succeeded (h.stage.trans hst) (h.error.trans herr) (by rw [h.after]; exact hchk)
      ⟨h.after.trans hran.after, h.computeUnitsLeft.trans hran.units, h.unmodelled.trans hran.modeled,
        hran.noInstructionError⟩

/-! ## A transaction without error -/

private theorem admitTxn_error {bank : Bank} {tx : Txn} {o : TxnOutcome} (rejected : admitTxn bank tx = .error o) :
    o.error.isSome = true := by
  unfold admitTxn at rejected
  simp only [] at rejected
  repeat' (split at rejected <;> first | contradiction | skip)
  all_goals cases rejected; rfl

/-- An outcome without error was not rejected: every rejection carries
its error. -/
theorem executeTxn_notRejected {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (run : executeTxn bank tx = o) (ok : o.error = none) : o.stage ≠ .rejected := by
  intro hs
  unfold executeTxn at run
  cases ha : admitTxn bank tx with
  | error r =>
    rw [ha] at run; subst run
    have := admitTxn_error ha
    simp_all
  | ok a =>
    rw [ha] at run
    simp only [] at run
    split at run
    · subst run; simp at ok
    · subst run
      simp only [] at hs ok
      rcases executeAdmitted_cases bank tx a (admitTxn_facts ha).base with
        ⟨_, herr⟩ | ⟨hnoop, _⟩ | ⟨_, _, _, _, _, ⟨hst, _⟩ | ⟨hst, _⟩⟩
      · simp [ok] at herr
      · rw [hnoop] at hs; cases hs
      · rcases hst with h | h <;> rw [h] at hs <;> cases hs
      · rw [hst] at hs; cases hs

/-- Facts about a successful transaction that the runtime supplies to a
program proof. Observations of modeling gaps are kept explicit. -/
structure Admitted.Successful (a : Admitted) (bank : Bank) (tx : Txn) (o : TxnOutcome) : Prop where
  executed : o.stage = .executed
  keys : o.keys = a.keys
  writable : o.writable = a.writable
  paid : a.feeBalance bank tx = .ok o.feePayerLamports
  after : o.after = (a.execution bank tx o.feePayerLamports).1.accounts
  units : o.computeUnitsLeft = (a.execution bank tx o.feePayerLamports).2.1
  modeled : o.unmodelled = (a.execution bank tx o.feePayerLamports).2.2.2
  noInstructionError : (a.execution bank tx o.feePayerLamports).2.2.1 = none

/-- A transaction without error was admitted and succeeded. -/
theorem executeTxn_success {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (run : executeTxn bank tx = o) (ok : o.error = none) :
    ∃ a, admitTxn bank tx = .ok a ∧ a.Successful bank tx o := by
  obtain ⟨a, inc⟩ := executeTxn_admitted run (executeTxn_notRejected run ok)
  refine ⟨a, inc.admitted, ?_⟩
  rcases inc.ending with ⟨-, herr, -, -⟩ | ⟨l, paid, ⟨-, herr⟩ | ⟨hst, -, -, ran⟩⟩
  · simp [ok] at herr
  · simp [ok] at herr
  · obtain rfl := paid.feePayerLamports.symm
    exact ⟨hst, inc.keys, inc.writable, paid.valid, ran.after, ran.units, ran.modeled, ran.noInstructionError⟩

end Svm
