import Svm.Spec.Block

/-!
# A transaction only touches its own accounts

Committing a transaction's outcome to a bank changes no account other than
those the transaction names.  Together with the account locks this is what
lets transactions with disjoint accounts be executed in any order.
-/

namespace Svm.SlotBank

theorem put_account_ne (b : SlotBank) (key k : Pubkey) (a : Account) (h : k ≠ key) :
    (b.put key a).account k = b.account k := by
  simp [put, h]

/-- A rejected transaction is not committed. -/
theorem commit_rejected (b : SlotBank) (tx : Txn) {o : TxnOutcome} (h : o.stage = .rejected) :
    b.commit tx o = b := by
  unfold commit; simp [h]

/-- Committing the writable accounts one by one leaves other keys alone. -/
theorem foldl_put_account (o : TxnOutcome) (k : Pubkey) (hk : k ∉ o.keys) :
    ∀ (l : List Nat) (b : SlotBank),
      (l.foldl (fun b i =>
        match o.keys[i]?, o.after[i]?, o.writable[i]? with
        | some k, some a, some true => b.put k a
        | _, _, _ => b) b).account k = b.account k := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons i rest ih =>
    intro b
    rw [List.foldl_cons, ih]
    split
    · rename_i key a hkey _ _
      apply put_account_ne
      intro heq
      subst heq
      exact hk (Array.mem_of_getElem? hkey)
    · rfl

/-- An account the transaction does not name is the same before and after
the transaction is committed. -/
theorem commitAccounts_account (b : SlotBank) (n : Nat) (o : TxnOutcome) (k : Pubkey)
    (hk : k ∉ o.keys) : (b.commitAccounts n o).account k = b.account k := by
  have hne : ∀ (i : Nat) (key : Pubkey), o.keys[i]? = some key → k ≠ key := by
    intro i key hkey heq
    subst heq
    exact hk (Array.mem_of_getElem? hkey)
  unfold commitAccounts
  split
  · rfl
  · rfl
  all_goals
    simp only []
    split
    · exact foldl_put_account o k hk _ b
    · have hnonce : ∀ b' : SlotBank, b'.account k = b.account k →
          (match o.nonce with
            | some n =>
              match o.keys[n.index]?, o.before[n.index]? with
              | some k, some a =>
                b'.put k { a with data := n.advancedData
                                  lamports := if n.index = 0 then o.feePayerLamports else a.lamports }
              | _, _ => b'
            | none => b').account k = b.account k := by
        intro b' hb'
        split
        · split
          · rename_i key a hkey _
            rw [put_account_ne _ _ _ _ (hne _ key hkey)]
            exact hb'
          · exact hb'
        · exact hb'
      split
      · exact hnonce b rfl
      · split
        · rename_i key a hkey _
          rw [put_account_ne _ _ _ _ (hne _ key hkey)]
          exact hnonce b rfl
        · exact hnonce b rfl

/-- The same for `commit`, which also accounts for the transaction's cost. -/
theorem commit_account (b : SlotBank) (tx : Txn) (o : TxnOutcome) (k : Pubkey)
    (hk : k ∉ o.keys) : (b.commit tx o).account k = b.account k := by
  unfold commit
  split
  · rfl
  · simp only []
    split
    · split <;> exact commitAccounts_account b tx.numSignatures o k hk
    · exact commitAccounts_account b tx.numSignatures o k hk

end Svm.SlotBank
