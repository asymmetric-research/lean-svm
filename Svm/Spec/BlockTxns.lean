import Svm.Spec.Block

/-!
# The transactions of a block

`executeBlockTxns` runs a block's transactions in order, each on the bank
the previous one left.
-/

namespace Svm

/-- Each transaction runs on the previous one's committed bank. The first
inclusion error ends the block without a bank or a list of partial results. -/
def executeBlockTxns (b : SlotBank) : List Txn → BlockResult (SlotBank × List TxnOutcome)
  | [] => .ok (b, [])
  | tx :: rest => do
    let o ← (executeTxn b.toBank tx).mapError .gap
    let next ← (b.commit tx o).mapError .failed
    let (last, os) ← executeBlockTxns next rest
    return (last, o :: os)

/-- Decompose a successful run without assuming that a failed step has a bank. -/
theorem executeBlockTxns_cons_ok {b last : SlotBank} {tx : Txn} {rest : List Txn} {os : List TxnOutcome}
    (h : executeBlockTxns b (tx :: rest) = .ok (last, os)) :
    ∃ o next tail, executeTxn b.toBank tx = .ok o ∧ b.commit tx o = .ok next ∧
      executeBlockTxns next rest = .ok (last, tail) ∧ os = o :: tail := by
  cases he : executeTxn b.toBank tx with
  | error g => simp [executeBlockTxns, he, Except.mapError, bind, Except.bind] at h
  | ok o =>
    simp only [executeBlockTxns, he, Except.mapError, bind, Except.bind] at h
    cases hc : b.commit tx o with
    | error e => simp [hc] at h
    | ok next =>
      cases hr : executeBlockTxns next rest with
      | error e => simp [hc, hr] at h
      | ok p =>
        obtain ⟨bank, tail⟩ := p
        simp [hc, hr, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨o, next, tail, rfl, hc, hr, rfl⟩

namespace SlotBank

theorem put_account_ne (b : SlotBank) (key k : Pubkey) (a : Account) (h : k ≠ key) :
    (b.put key a).account k = b.account k := by
  simp [account_put, h]

theorem foldl_commitStep_account (keys : Array Pubkey) (writable : Array Bool) (after : Array Account)
    (k : Pubkey) (hk : ∀ i : Nat, keys[i]? = some k → writable[i]? ≠ some true) :
    ∀ (l : List Nat) (b : SlotBank), (l.foldl (commitStep keys writable after) b).account k = b.account k := by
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

theorem rollback_account (b : SlotBank) (p : PaidTxn) (k : Pubkey)
    (hpayer : p.admitted.keys[0]? ≠ some k)
    (hnonce : ∀ n, p.admitted.nonce = some n → p.admitted.keys[n.index]? ≠ some k) :
    (b.rollback p).account k = b.account k := by
  have nonceStep :
      (match p.admitted.nonce with
        | some n =>
          match p.admitted.keys[n.index]?, p.admitted.before[n.index]? with
          | some k, some a =>
            b.put k { a with data := n.advancedData
                             lamports := if n.index = 0 then p.feePayerLamports else a.lamports }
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

/-- An account the transaction does not name is the same before and after
the transaction is committed. -/
theorem commitAccounts_account (b : SlotBank) (n : Nat) (o : TxnOutcome) (k : Pubkey)
    (hk : k ∉ o.keys) : (b.commitAccounts n o).account k = b.account k := by
  have absent (i : Nat) : o.keys[i]? ≠ some k := fun hi => hk (Array.mem_of_getElem? hi)
  cases o with
  | rejected | noop => rfl
  | feesOnly p _ _ => exact rollback_account b p k (absent 0) (fun n _ => absent n.index)
  | executed r err =>
    cases err with
    | none =>
      exact foldl_commitStep_account r.admitted.keys r.admitted.writable r.after k
        (fun i hi => (absent i hi).elim) _ b
    | some _ => exact rollback_account b r.toPaidTxn k (absent 0) (fun n _ => absent n.index)

theorem commit_ok_not_rejected {b next : SlotBank} {tx : Txn} {o : TxnOutcome}
    (hc : b.commit tx o = .ok next) : o.stage ≠ .rejected := by
  intro h
  cases o <;> contradiction

theorem commit_ok_accounts {b next : SlotBank} {tx : Txn} {o : TxnOutcome}
    (hc : b.commit tx o = .ok next) : next.account = (b.commitAccounts tx.numSignatures o).account := by
  unfold commit at hc
  split at hc <;> simp only [reduceCtorEq] at hc
  split at hc <;> simp only [reduceCtorEq, Except.ok.injEq] at hc
  subst next
  split <;> rfl

/-- The same for a successful `commit`. -/
theorem commit_account (b : SlotBank) (tx : Txn) (o : TxnOutcome) (k : Pubkey)
    (hk : k ∉ o.keys) {next : SlotBank} (hc : b.commit tx o = .ok next) : next.account k = b.account k := by
  rw [commit_ok_accounts hc, commitAccounts_account b tx.numSignatures o k hk]

end SlotBank

end Svm
