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
  rw [SlotBank.commitAccounts_account_cases]
  split
  · rfl
  · simpa [herr] using b.rollback_account o k hfee hnonce

end Svm.Examples.PToken
