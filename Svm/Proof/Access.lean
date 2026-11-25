import Svm.Proof.Replay

/-!
# What a transaction can change

Statements about the effect of committing a transaction on the bank's
accounts, for arbitrary programs.  They follow from what `commit` stores,
not from anything programs do:

* an account the transaction does not list as writable is not changed
  (`commit_unwritten`); in particular accounts it does not name at all
  (`commit_account`);
* a transaction that fails changes nothing but its fee payer and, if it
  used one, its nonce account (`commit_failed_untouched`): whatever its
  programs did before the failure is discarded.

Not proved here: which program may change which writable account *during*
execution (data and lamports only by the owner, and so on).  The rules are
checked where accounts are written (`Svm/Spec/Runtime/Borrowed.lean`,
with the local statements in `Svm/Proof/AccountRules.lean`); that every
write of the executor goes through them is not a theorem yet.
-/

namespace Svm

/-- A reserved key (a builtin program or a sysvar) is never writable. -/
theorem isWritable_reserved (tx : Txn) (keys : Array Pubkey) (i : Nat) (k : Pubkey)
    (hi : keys[i]? = some k) (hk : k ∈ reservedKeys) : tx.isWritable keys i = false := by
  unfold Txn.isWritable
  simp [hi, hk]

namespace SlotBank

/-- **No transaction changes a builtin program or a sysvar.**  Committing
a transaction, whatever its programs do, leaves every reserved key's
account as it was, unless the key is the transaction's fee payer or its
nonce account. -/
theorem commit_reserved (b : SlotBank) (tx : Txn) (a : Admitted) (k : Pubkey)
    (ha : admitTxn b.toBank tx = .ok a) (hk : k ∈ reservedKeys)
    (hpayer : a.keys[0]? ≠ some k)
    (hnonce : ∀ n, a.nonce = some n → a.keys[n.index]? ≠ some k)
    {o : TxnOutcome} (ran : executeTxn b.toBank tx = .ok o) {next : SlotBank} (hc : b.commit tx o = .ok next) : next.account k = b.account k := by
  rw [commit_ok_accounts hc]
  have inc := executeTxn_included ha ran (commit_ok_not_rejected hc)
  apply commit_unwritten
  intro i hi
  rw [inc.keys] at hi
  refine ⟨fun h0 => hpayer (h0 ▸ hi), ?_, ?_⟩
  · rw [inc.writable, inc.facts.writable]
    intro hw
    have hlt : i < a.keys.size := (Array.getElem?_eq_some_iff.mp hi).choose
    simp [hlt, isWritable_reserved tx a.keys i k hi hk] at hw
  · intro n hn hidx
    exact hnonce n (inc.nonce ▸ hn) (hidx ▸ hi)

end SlotBank
end Svm
