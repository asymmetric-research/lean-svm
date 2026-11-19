import Svm.Proof.Commit
import Svm.Spec.Runtime.Invoke

/-! Runtime facts applying to p-token and every other program. They do not
establish conservation of token amounts encoded inside account data. -/
namespace Svm.Examples.PToken

/-- An instruction cannot pass the runtime's balance check with a changed
sum of lamports. `instrLamports` counts duplicate accounts only once. -/
theorem pop_conserves_lamports (t : TxnCtx) (frame : InstrFrame) (rest : List InstrFrame)
    (hstack : t.stack = frame :: rest) (hok : t.pop.2 = .ok ()) :
    t.instrLamports frame.instr = frame.startLamports := by
  by_cases he : t.instrLamports frame.instr = frame.startLamports
  · exact he
  · simp [TxnCtx.pop, hstack, he] at hok

/-- A failed transaction commits no changes to any account other than its
fee payer and durable nonce. This covers partial writes before a late error,
including failure of a later instruction in the same transaction. -/
theorem failed_commit_preserves_account (b : SlotBank) (n : Nat) (o : TxnOutcome) (k : Pubkey)
    (herr : o.error.isNone = false)
    (hfee : o.keys[0]? ≠ some k)
    (hnonce : ∀ nonce, o.nonce = some nonce → o.keys[nonce.index]? ≠ some k) :
    (b.commitAccounts n o).account k = b.account k := by
  have hput : ∀ (b' : SlotBank) (idx : Nat) (key : Pubkey) (a : Account),
      o.keys[idx]? = some key → o.keys[idx]? ≠ some k →
      (b'.put key a).account k = b'.account k := by
    intro b' idx key a hk hne
    apply SlotBank.put_account_ne
    intro heq
    subst heq
    exact hne hk
  have hnonce' : ∀ b' : SlotBank,
      (match o.nonce with
      | some nonce =>
        match o.keys[nonce.index]?, o.before[nonce.index]? with
        | some key, some a => b'.put key { a with data := nonce.advancedData, lamports := if nonce.index = 0 then o.feePayerLamports else a.lamports }
        | _, _ => b'
      | none => b').account k = b'.account k := by
    intro b'
    split
    · rename_i nonce hn
      split
      · rename_i key a hk _
        exact hput b' nonce.index key _ hk (hnonce nonce hn)
      · rfl
    · rfl
  unfold SlotBank.commitAccounts
  split
  · rfl
  · rfl
  all_goals
    simp only [herr, Bool.false_eq_true, ↓reduceIte]
    unfold SlotBank.rollback
    simp only []
    split
    · exact hnonce' b
    · split
      · rename_i key a hk _
        rw [hput _ 0 key _ hk hfee]
        exact hnonce' b
      · exact hnonce' b

end Svm.Examples.PToken
