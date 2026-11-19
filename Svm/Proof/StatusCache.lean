import Svm.Proof.Commit

/-!
# Replay protection

A transaction that the bank has recorded as processed is not executed
again.  Recording happens when a transaction is committed
(`SlotBank.commit`); the check is in `executeTxn`.  Transactions with a
durable nonce are outside both: executing one advances its nonce.
-/

namespace Svm

namespace SlotBank

/-- Recording a transaction makes it processed. -/
theorem isProcessed_recordProcessed (b : SlotBank) (tx : Txn) :
    (b.recordProcessed tx).isProcessed tx = true := by
  unfold recordProcessed isProcessed
  by_cases h : b.processed.any (·.1 = tx.recentBlockhash)
  · simp only [h, ite_true, List.any_map, List.any_eq_true, Function.comp]
    simp only [List.any_eq_true] at h
    obtain ⟨p, hp, hh⟩ := h
    refine ⟨p, hp, ?_⟩
    simp_all
  · simp [h]

/-- Recording a transaction keeps the others processed. -/
theorem isProcessed_recordProcessed_of (b : SlotBank) (tx tx' : Txn)
    (h : b.isProcessed tx = true) : (b.recordProcessed tx').isProcessed tx = true := by
  unfold isProcessed at h
  unfold recordProcessed isProcessed
  simp only [List.any_eq_true] at h
  obtain ⟨p, hp, hh⟩ := h
  by_cases hg : b.processed.any (·.1 = tx'.recentBlockhash)
  · simp only [hg, ite_true, List.any_map, List.any_eq_true, Function.comp]
    refine ⟨p, hp, ?_⟩
    by_cases e : p.1 = tx'.recentBlockhash <;> simp_all
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨p, hp, hh⟩)

end SlotBank

/-- The status cache check: a transaction the bank has processed gets past
rejection only if it was admitted with a durable nonce. -/
theorem executeTxn_alreadyProcessed (bank : Bank) (tx : Txn)
    (hp : bank.alreadyProcessed tx = true) (hs : (executeTxn bank tx).stage ≠ .rejected) :
    ∃ a, admitTxn bank tx = .ok a ∧ a.nonce.isSome = true := by
  unfold executeTxn at hs
  cases h : admitTxn bank tx with
  | error o => simp [h] at hs
  | ok a =>
    refine ⟨a, rfl, ?_⟩
    simp only [h, hp, Bool.and_true] at hs
    cases hn : a.nonce with
    | none => simp [hn] at hs
    | some n => rfl

namespace SlotBank

/-- A processed transaction stays processed when another is committed. -/
theorem commit_isProcessed_of (b : SlotBank) (tx tx' : Txn) (o : TxnOutcome)
    (h : b.isProcessed tx = true) : (b.commit tx' o).isProcessed tx = true := by
  have hc : (b.commitAccounts tx'.numSignatures o).isProcessed tx = true := by
    unfold isProcessed at h ⊢; rw [commitAccounts_processed]; exact h
  unfold commit
  split
  · exact h
  · simp only []
    split
    · split
      · exact isProcessed_recordProcessed_of _ tx tx' hc
      · exact hc
    · exact hc

/-- A committed transaction without a durable nonce is processed from then
on, unless it did not fit in the block (which makes the block invalid). -/
theorem commit_isProcessed (b : SlotBank) (tx : Txn) (o : TxnOutcome)
    (hs : o.stage ≠ .rejected) (hn : o.nonce = none) :
    (b.commit tx o).isProcessed tx = true ∨ (b.commit tx o).costExceeded = true := by
  unfold commit
  simp only [hs, ite_false]
  split
  · left; simp only [hn, Option.isNone_none, ite_true]; exact isProcessed_recordProcessed _ tx
  · right; rfl

/-- Replay protection: on a bank that has processed `tx`, executing `tx`
again is rejected unless `tx` was admitted with a durable nonce. -/
theorem replay_rejected (b : SlotBank) (tx : Txn) (hp : b.isProcessed tx = true)
    (hs : (executeTxn b.toBank tx).stage ≠ .rejected) :
    ∃ a, admitTxn b.toBank tx = .ok a ∧ a.nonce.isSome = true :=
  executeTxn_alreadyProcessed b.toBank tx hp hs

end SlotBank

end Svm
