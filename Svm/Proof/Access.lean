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

namespace Svm.SlotBank

theorem foldl_commitStep_account (o : TxnOutcome) (k : Pubkey)
    (hk : ∀ i : Nat, o.keys[i]? = some k → o.writable[i]? ≠ some true) :
    ∀ (l : List Nat) (b : SlotBank), (l.foldl (commitStep o) b).account k = b.account k := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons i rest ih =>
    intro b
    rw [List.foldl_cons, ih]
    unfold commitStep
    split
    · rename_i key a hkey _ hw
      apply put_account_ne
      intro heq
      subst heq
      exact hk i hkey hw
    · rfl

/-- What a failed transaction stores: its nonce account, then its fee
payer. -/
def rollback (b : SlotBank) (o : TxnOutcome) : SlotBank :=
  let b := match o.nonce with
    | some n =>
      match o.keys[n.index]?, o.before[n.index]? with
      | some k, some a =>
        b.put k { a with data := n.advancedData
                         lamports := if n.index = 0 then o.feePayerLamports else a.lamports }
      | _, _ => b
    | none => b
  if (o.nonce.map (·.index)) = some 0 then b
  else match o.keys[0]?, o.before[0]? with
    | some k, some a => b.put k { a with lamports := o.feePayerLamports }
    | _, _ => b

theorem rollback_account (b : SlotBank) (o : TxnOutcome) (k : Pubkey)
    (hpayer : o.keys[0]? ≠ some k)
    (hnonce : ∀ n, o.nonce = some n → o.keys[n.index]? ≠ some k) :
    (b.rollback o).account k = b.account k := by
  have nonceStep :
      (match o.nonce with
        | some n =>
          match o.keys[n.index]?, o.before[n.index]? with
          | some k, some a =>
            b.put k { a with data := n.advancedData
                             lamports := if n.index = 0 then o.feePayerLamports else a.lamports }
          | _, _ => b
        | none => b).account k = b.account k := by
    split
    · rename_i n hn
      split
      · rename_i kn an hkn _
        apply put_account_ne
        intro e
        subst e
        exact hnonce n hn hkn
      · rfl
    · rfl
  unfold rollback
  simp only []
  split
  · exact nonceStep
  · split
    · rename_i k0 a0 hk0 _
      refine (put_account_ne _ _ _ _ ?_).trans nonceStep
      intro e
      subst e
      exact hpayer hk0
    · exact nonceStep

/-- The accounts after committing, by outcome. -/
theorem commitAccounts_account_cases (b : SlotBank) (num : Nat) (o : TxnOutcome) :
    (b.commitAccounts num o).account =
      if o.stage = .rejected ∨ o.stage = .noop then b.account
      else if o.error.isNone then ((List.range o.keys.size).foldl (commitStep o) b).account
      else (b.rollback o).account := by
  unfold commitAccounts
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]
  all_goals
    rename_i h
    simp only [h, reduceCtorEq, or_self, ite_false]
    split <;> rfl

/-- **Only writable accounts change.**  Committing a transaction leaves
untouched every account that the transaction does not list as writable,
other than its fee payer and its nonce account.  This holds for every
outcome and whatever the transaction's programs do. -/
theorem commit_unwritten (b : SlotBank) (tx : Txn) (o : TxnOutcome) (k : Pubkey)
    (hk : ∀ i : Nat, o.keys[i]? = some k →
      i ≠ 0 ∧ o.writable[i]? ≠ some true ∧ ∀ n, o.nonce = some n → n.index ≠ i) :
    (b.commit tx o).account k = b.account k := by
  by_cases hs : o.stage = .rejected
  · unfold commit; simp [hs]
  rw [commit_account_eq b tx o hs, commitAccounts_account_cases]
  split
  · rfl
  · split
    · exact foldl_commitStep_account o k (fun i hi => (hk i hi).2.1) _ b
    · exact rollback_account b o k (fun h => (hk 0 h).1 rfl)
        (fun n hn h => (hk n.index h).2.2 n hn rfl)

/-- **A failed transaction is discarded.**  Committing a transaction that
failed, whatever its programs did before failing, changes no account other
than its fee payer and its nonce account. -/
theorem commit_failed_untouched (b : SlotBank) (tx : Txn) (o : TxnOutcome) (k : Pubkey)
    (herr : o.error.isNone = false)
    (hpayer : o.keys[0]? ≠ some k)
    (hnonce : ∀ n, o.nonce = some n → o.keys[n.index]? ≠ some k) :
    (b.commit tx o).account k = b.account k := by
  by_cases hs : o.stage = .rejected
  · unfold commit; simp [hs]
  rw [commit_account_eq b tx o hs, commitAccounts_account_cases]
  split
  · rfl
  · simp only [herr, Bool.false_eq_true, ite_false]
    exact rollback_account b o k hpayer hnonce

end Svm.SlotBank

namespace Svm

/-- The writability an admitted transaction runs with is the message's,
after the demotion of reserved keys and program ids. -/
theorem admitTxn_writable {bank : Bank} {tx : Txn} {a : Admitted} (h : admitTxn bank tx = .ok a) :
    a.writable = (Array.range a.keys.size).map (tx.isWritable a.keys) := by
  unfold admitTxn at h
  simp only [] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [Except.ok.injEq] at h
  subst h
  rfl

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
    (hnonce : ∀ n, a.nonce = some n → a.keys[n.index]? ≠ some k) :
    (b.commit tx (executeTxn b.toBank tx)).account k = b.account k := by
  by_cases hs : (executeTxn b.toBank tx).stage = .rejected
  · unfold commit; simp [hs]
  obtain ⟨_, _, _, _, hbase⟩ := admitTxn_ok ha
  have hshape : executeTxn b.toBank tx = { executeAdmitted b.toBank tx a with
      keys := a.keys, before := a.before
      nonce := if (executeAdmitted b.toBank tx a).stage = .rejected then none else a.nonce } := by
    generalize ho : executeTxn b.toBank tx = o at hs
    unfold executeTxn at ho
    simp only [ha] at ho
    split at ho
    · subst ho; simp at hs
    · exact ho.symm
  apply commit_unwritten
  intro i hi
  rw [hshape] at hi ⊢
  simp only [] at hi ⊢
  refine ⟨fun h0 => hpayer (h0 ▸ hi), ?_, ?_⟩
  · rw [executeAdmitted_writable b.toBank tx a hbase, admitTxn_writable ha]
    intro hw
    have hlt : i < a.keys.size := by
      rcases Nat.lt_or_ge i a.keys.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hi
    simp [hlt, isWritable_reserved tx a.keys i k hi hk] at hw
  · intro n hn hidx
    split at hn
    · simp at hn
    · exact hnonce n hn (hidx ▸ hi)

end SlotBank
end Svm
