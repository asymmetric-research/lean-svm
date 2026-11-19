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

end Admitted.Included

/-! ## How an included transaction ended -/

/-- The fee payer paid the fee, which left it `l` lamports. -/
structure Admitted.Paid (bank : Bank) (tx : Txn) (a : Admitted) (o : TxnOutcome) (l : Nat) : Prop where
  valid : validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
    (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1)) = .ok l
  feePayerLamports : o.feePayerLamports = l
  signatureFee : o.signatureFee = tx.signatureFee
  priorityFee : o.priorityFee = a.budget.priorityFee

/-- After paying the fee, leaving the fee payer `l` lamports, the
transaction failed (in loading, in running, or in the checks after) or
succeeded. -/
inductive Admitted.Result (bank : Bank) (tx : Txn) (a : Admitted) (o : TxnOutcome) (l : Nat) : Prop
  | failed (stage : o.stage = .feesOnly ∨ o.stage = .executed) (error : o.error.isNone = false)
  | succeeded (stage : o.stage = .executed) (error : o.error = none)
      (checked : checkAfter bank a.rent a.keys a.writable a.before o.after l = .ok ())

/-- How an included transaction ended: without effect and without fee
(the fee payer could not pay, under `relax_fee_payer_constraint`), or with
the fee paid and a result. -/
inductive Admitted.Ending (bank : Bank) (tx : Txn) (a : Admitted) (o : TxnOutcome) : Prop
  | noop (stage : o.stage = .noop) (signatureFee : o.signatureFee = 0) (priorityFee : o.priorityFee = 0)
  | paid (l : Nat) (paid : a.Paid bank tx o l) (result : a.Result bank tx o l)

/-- The outcomes of an admitted transaction: rejected; included without
effect and without fee; or the fee payer paid the fee, and then the
transaction either failed or passed the balance check. -/
private theorem executeAdmitted_cases (bank : Bank) (tx : Txn) (a : Admitted)
    (hbase : a.base = { stage := .rejected, keys := a.keys, writable := a.writable, before := a.before
                        budget := a.budget, computeUnitsLeft := a.budget.unitLimit }) :
    (executeAdmitted bank tx a).stage = .rejected ∨
    ((executeAdmitted bank tx a).stage = .noop ∧ (executeAdmitted bank tx a).signatureFee = 0 ∧
      (executeAdmitted bank tx a).priorityFee = 0) ∨
    (∃ l, validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
            (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1)) = .ok l ∧
      (executeAdmitted bank tx a).feePayerLamports = l ∧
      (executeAdmitted bank tx a).signatureFee = tx.signatureFee ∧
      (executeAdmitted bank tx a).priorityFee = a.budget.priorityFee ∧
      ((((executeAdmitted bank tx a).stage = .feesOnly ∨ (executeAdmitted bank tx a).stage = .executed) ∧
          (executeAdmitted bank tx a).error.isNone = false) ∨
       ((executeAdmitted bank tx a).stage = .executed ∧ (executeAdmitted bank tx a).error = none ∧
          checkAfter bank a.rent a.keys a.writable a.before (executeAdmitted bank tx a).after l = .ok ()))) := by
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
      · split
        · exact ⟨rfl, rfl, rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩
        · rename_i hchk
          exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, by simp [hbase], hchk⟩⟩

theorem Admitted.Included.ending {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    (h : a.Included bank tx o) : a.Ending bank tx o := by
  rcases executeAdmitted_cases bank tx a h.facts.base with
    hrej | ⟨hnoop, hz1, hz2⟩ | ⟨l, hval, hl, hsf, hpf, ⟨hst, herr⟩ | ⟨hst, herr, hchk⟩⟩
  · exact absurd (h.stage.trans hrej) h.notRejected
  · exact .noop (h.stage.trans hnoop) (h.signatureFee.trans hz1) (h.priorityFee.trans hz2)
  all_goals
    have paid : a.Paid bank tx o l :=
      ⟨hval, h.feePayerLamports.trans hl, h.signatureFee.trans hsf, h.priorityFee.trans hpf⟩
    refine .paid l paid ?_
  · exact .failed (by rw [h.stage]; exact hst) (by rw [h.error]; exact herr)
  · exact .succeeded (h.stage.trans hst) (h.error.trans herr) (by rw [h.after]; exact hchk)

end Svm
