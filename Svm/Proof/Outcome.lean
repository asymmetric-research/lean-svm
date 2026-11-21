import Svm.Proof.Admission

/-!
# What `executeTxn` returns

When `executeTxn` produces a modelled outcome, it either rejects the transaction
or returns what `executeAdmitted` made of it, with admission's keys, accounts and nonce.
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
  outcome : ∃ r, executeAdmitted bank tx a = .ok r ∧ o = { r with keys := a.keys, before := a.before, nonce := a.nonce }

noncomputable abbrev Admitted.Included.raw (h : Admitted.Included bank tx a o) := h.outcome.choose

theorem Admitted.Included.run (h : Admitted.Included bank tx a o) : executeAdmitted bank tx a = .ok h.raw :=
  h.outcome.choose_spec.1

theorem Admitted.Included.eq (h : Admitted.Included bank tx a o) :
    o = { h.raw with keys := a.keys, before := a.before, nonce := a.nonce } := h.outcome.choose_spec.2

/-- `executeAdmitted` keeps the writability admission recorded. -/
private theorem executeAdmitted_writable (bank : Bank) (tx : Txn) (a : Admitted)
    (hbase : a.base = { stage := .rejected, keys := a.keys, writable := a.writable, before := a.before
                        budget := a.budget, computeUnitsLeft := a.budget.unitLimit }) :
    ∀ {r}, executeAdmitted bank tx a = .ok r → r.writable = a.writable := by
  intro r run
  unfold executeAdmitted at run
  simp only [] at run
  repeat' split at run
  all_goals cases run <;> simp [hbase]

theorem executeTxn_included {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    (ha : admitTxn bank tx = .ok a) (ho : executeTxn bank tx = .ok o) (hs : o.stage ≠ .rejected) :
    a.Included bank tx o := by
  refine ⟨ha, hs, ?_⟩
  unfold executeTxn at ho
  simp only [ha] at ho
  split at ho
  · cases ho; contradiction
  · cases hr : executeAdmitted bank tx a with
    | error g => simp [hr, bind, Except.bind] at ho
    | ok r =>
      simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ho
      subst o
      exact ⟨r, rfl, by simp_all⟩

/-- A transaction `executeTxn` did not reject was admitted. -/
theorem executeTxn_admitted {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (ho : executeTxn bank tx = .ok o) (hs : o.stage ≠ .rejected) :
    ∃ a : Admitted, a.Included bank tx o := by
  cases ha : admitTxn bank tx with
  | error e =>
    unfold executeTxn at ho
    simp only [ha] at ho
    cases ho; contradiction
  | ok a => exact ⟨a, executeTxn_included ha ho hs⟩

namespace Admitted.Included
variable {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}

theorem facts (h : a.Included bank tx o) : a.Facts bank tx := admitTxn_facts h.admitted

theorem keys (h : a.Included bank tx o) : o.keys = a.keys := by
  have e := congrArg TxnOutcome.keys h.eq; exact e

theorem before (h : a.Included bank tx o) : o.before = a.before := by
  have e := congrArg TxnOutcome.before h.eq; exact e

theorem nonce (h : a.Included bank tx o) : o.nonce = a.nonce := by
  have e := congrArg TxnOutcome.nonce h.eq; exact e

theorem writable (h : a.Included bank tx o) : o.writable = a.writable := by
  exact (congrArg TxnOutcome.writable h.eq).trans (executeAdmitted_writable bank tx a h.facts.base (r := h.raw) h.run)

theorem stage (h : a.Included bank tx o) : o.stage = h.raw.stage := by
  have e := congrArg TxnOutcome.stage h.eq; exact e

theorem error (h : a.Included bank tx o) : o.error = h.raw.error := by
  have e := congrArg TxnOutcome.error h.eq; exact e

theorem after (h : a.Included bank tx o) : o.after = h.raw.after := by
  have e := congrArg TxnOutcome.after h.eq; exact e

theorem signatureFee (h : a.Included bank tx o) :
    o.signatureFee = h.raw.signatureFee := by
  have e := congrArg TxnOutcome.signatureFee h.eq; exact e

theorem priorityFee (h : a.Included bank tx o) :
    o.priorityFee = h.raw.priorityFee := by
  have e := congrArg TxnOutcome.priorityFee h.eq; exact e

theorem feePayerLamports (h : a.Included bank tx o) :
    o.feePayerLamports = h.raw.feePayerLamports := by
  have e := congrArg TxnOutcome.feePayerLamports h.eq; exact e

theorem computeUnitsLeft (h : a.Included bank tx o) :
    o.computeUnitsLeft = h.raw.computeUnitsLeft := by
  have e := congrArg TxnOutcome.computeUnitsLeft h.eq; exact e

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

/-- The outcome's accounts and remaining compute units are what the
instruction loop returned when it started with the fee payer at `l`
lamports, and no instruction failed. -/
structure Admitted.Ran (bank : Bank) (tx : Txn) (a : Admitted) (o : TxnOutcome) (l : Nat) : Prop where
  after : o.after = (a.execution bank tx l).txn.accounts
  units : o.computeUnitsLeft = (a.execution bank tx l).cuLeft
  noInstructionError : (a.execution bank tx l).status = .ok ()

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
    ∀ {r}, executeAdmitted bank tx a = .ok r →
    (r.stage = .rejected ∧ r.error.isNone = false) ∨
    (r.stage = .noop ∧ r.error.isNone = false ∧
      r.signatureFee = 0 ∧ r.priorityFee = 0) ∨
    (∃ l, validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
            (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1)) = .ok l ∧
      r.feePayerLamports = l ∧
      r.signatureFee = tx.signatureFee ∧
      r.priorityFee = a.budget.priorityFee ∧
      (((r.stage = .feesOnly ∨ r.stage = .executed) ∧
          r.error.isNone = false) ∨
       (r.stage = .executed ∧ r.error = none ∧
          checkAfter bank a.rent a.keys a.writable a.before r.after l = .ok () ∧
          a.Ran bank tx r l))) := by
  intro r run
  unfold executeAdmitted at run
  simp only [] at run
  split at run
  · -- The fee payer cannot pay.
    split at run
    · cases run; right; left; simp [hbase]
    · cases run; left; simp [hbase]
  · rename_i l hval
    have hval' : validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
        (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1)) = .ok l := by
      split at hval
      · exact hval
      · simp at hval
    right; right
    refine ⟨l, hval', ?_⟩
    split at run
    · cases run; exact ⟨rfl, rfl, rfl, Or.inl ⟨Or.inl rfl, rfl⟩⟩
    · split at run
      · cases run
      · cases run; exact ⟨rfl, rfl, rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩
      · rename_i hnone
        split at run
        · cases run; exact ⟨rfl, rfl, rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩
        · rename_i hchk
          cases run
          exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, by simp [hbase], hchk, rfl, rfl, hnone⟩⟩

theorem Admitted.Included.ending {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    (h : a.Included bank tx o) : a.Ending bank tx o := by
  rcases executeAdmitted_cases bank tx a h.facts.base h.run with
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
      ⟨h.after.trans hran.after, h.computeUnitsLeft.trans hran.units,
        hran.noInstructionError⟩

/-! ## A transaction without error -/

private theorem bind_mapError (step : Except ε α) (reject : ε → ε') (next : α → Except ε' β) :
    (step.mapError reject >>= next) = (match step with
      | .error e => .error (reject e)
      | .ok x => next x) := by cases step <;> rfl

private theorem admitTxn_error {bank : Bank} {tx : Txn} {o : TxnOutcome} (rejected : admitTxn bank tx = .error o) :
    o.error.isSome = true := by
  unfold admitTxn at rejected
  simp only [bind_mapError] at rejected
  repeat' (split at rejected <;> first | contradiction | skip)
  all_goals cases rejected; rfl

/-- An outcome without error was not rejected: every rejection carries
its error. -/
theorem executeTxn_notRejected {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (run : executeTxn bank tx = .ok o) (ok : o.error = none) : o.stage ≠ .rejected := by
  intro hs
  unfold executeTxn at run
  cases ha : admitTxn bank tx with
  | error r =>
    rw [ha] at run; cases run
    have := admitTxn_error ha
    simp_all
  | ok a =>
    rw [ha] at run
    simp only [] at run
    split at run
    · cases run; simp at ok
    · cases hr : executeAdmitted bank tx a with
      | error g => simp [hr, bind, Except.bind] at run
      | ok r =>
      simp [hr, bind, Except.bind, pure, Except.pure] at run
      subst o
      simp only [] at hs ok
      rcases executeAdmitted_cases bank tx a (admitTxn_facts ha).base hr with
        ⟨_, herr⟩ | ⟨hnoop, _⟩ | ⟨_, _, _, _, _, ⟨hst, _⟩ | ⟨hst, _⟩⟩
      · simp [ok] at herr
      · rw [hnoop] at hs; cases hs
      · rcases hst with h | h <;> rw [h] at hs <;> cases hs
      · rw [hst] at hs; cases hs

/-- Facts about a successful transaction that the runtime supplies to a program proof. -/
structure Admitted.Successful (a : Admitted) (bank : Bank) (tx : Txn) (o : TxnOutcome) : Prop where
  executed : o.stage = .executed
  keys : o.keys = a.keys
  writable : o.writable = a.writable
  paid : a.feeBalance bank tx = .ok o.feePayerLamports
  after : o.after = (a.execution bank tx o.feePayerLamports).txn.accounts
  units : o.computeUnitsLeft = (a.execution bank tx o.feePayerLamports).cuLeft
  noInstructionError : (a.execution bank tx o.feePayerLamports).status = .ok ()

/-- A transaction without error was admitted and succeeded. -/
theorem executeTxn_success {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (run : executeTxn bank tx = .ok o) (ok : o.error = none) :
    ∃ a, admitTxn bank tx = .ok a ∧ a.Successful bank tx o := by
  obtain ⟨a, inc⟩ := executeTxn_admitted run (executeTxn_notRejected run ok)
  refine ⟨a, inc.admitted, ?_⟩
  rcases inc.ending with ⟨-, herr, -, -⟩ | ⟨l, paid, ⟨-, herr⟩ | ⟨hst, -, -, ran⟩⟩
  · simp [ok] at herr
  · simp [ok] at herr
  · obtain rfl := paid.feePayerLamports.symm
    exact ⟨hst, inc.keys, inc.writable, paid.valid, ran.after, ran.units, ran.noInstructionError⟩

end Svm
