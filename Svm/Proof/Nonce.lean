import Svm.Proof.Lib.Bytes
import Svm.Proof.StatusCache
import Svm.Proof.Memory

/-!
# Durable nonces are used once

A transaction is admitted on a durable nonce only if the nonce account
stores the value the transaction names as its blockhash, and that value is
not the one the nonce would advance to.  So once the account stores
anything else, or stops being a nonce account, the same transaction is
rejected.
-/

namespace Svm

/-- What `nonceUse` established when it accepts. -/
theorem nonceUse_some {bank : Bank} {tx : Txn} {keys : Array Pubkey} {writable : Array Bool}
    {accounts : Array Account} {n : NonceInfo}
    (h : nonceUse bank tx keys writable accounts = some n) :
    ∃ acct authority,
      accounts[n.index]? = some acct ∧
      storedNonce acct = some (authority, tx.recentBlockhash) ∧
      n.index < tx.staticKeys.size ∧
      (tx.instrs[0]?.bind (·.accounts[0]?)) = some n.index ∧
      System.durableNonce (bank.blockhashQueue.back?.getD (ByteArray.empty, 0)).1 ≠ tx.recentBlockhash := by
  unfold nonceUse at h
  simp only [] at h
  split at h
  · contradiction
  rename_i hnext
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i _ ixv hix _ nonceIdx hidx
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i hw
  split at h
  · contradiction
  rename_i acct hacct
  split at h
  · contradiction
  rename_i authority durable hst
  split at h
  · contradiction
  rename_i hd
  split at h
  · contradiction
  split at h
  · contradiction
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨acct, authority, hacct, ?_, ?_, ?_, hnext⟩
  · simp only [ne_eq, Decidable.not_not] at hd
    rw [hst, hd]
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Nat.not_le] at hw
    exact hw.2
  · simp [hix, hidx]

/-- The first instruction of a transaction admitted on a nonce: a system
program instruction with the tag of `AdvanceNonceAccount`, whose first
account is the nonce account, which is writable. -/
theorem nonceUse_shape {bank : Bank} {tx : Txn} {keys : Array Pubkey} {writable : Array Bool}
    {accounts : Array Account} {n : NonceInfo}
    (h : nonceUse bank tx keys writable accounts = some n) :
    ∃ ix, tx.instrs[0]? = some ix ∧ ix.accounts[0]? = some n.index ∧
      tx.staticKeys[ix.programIdx]? = some Pubkey.systemProgram ∧
      4 ≤ ix.data.size ∧ loadLE ix.data 0 4 = 4 ∧ writable.getD n.index false = true := by
  unfold nonceUse at h
  simp only [] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i _ ixv hix _ nonceIdx hidx
  split at h
  · contradiction
  rename_i hprog
  split at h
  · contradiction
  rename_i hdata
  split at h
  · contradiction
  rename_i hw
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, ne_eq, Decidable.not_not,
    Bool.not_eq_true', Nat.not_le] at hprog hdata hw
  exact ⟨ixv, hix, hidx, hprog, hdata.1, hdata.2, by simpa using hw.1⟩

/-- What the age check established when it accepts a nonce. -/
theorem checkAge_nonce {bank : Bank} {tx : Txn} {keys : Array Pubkey} {writable : Array Bool}
    {accounts : Array Account} {n : NonceInfo}
    (h : checkAge bank tx keys writable accounts = .ok (some n)) :
    nonceUse bank tx keys writable accounts = some n := by
  unfold checkAge at h
  simp only [] at h
  split at h
  · simp at h
  · split at h
    · rename_i m hm
      simp only [Except.ok.injEq, Option.some.injEq] at h
      rw [hm, h]
    · simp at h

/-- The shape of an admitted transaction: its accounts are the bank's, and
its nonce is what the age check found. -/
theorem admitTxn_ok {bank : Bank} {tx : Txn} {a : Admitted} (h : admitTxn bank tx = .ok a) :
    (∃ lookedUp, a.keys = tx.staticKeys ++ lookedUp) ∧
    a.before = a.keys.map (fun k => (bank.account k).getD emptyAccount) ∧
    checkAge bank tx a.keys a.writable a.before = .ok a.nonce ∧
    ¬ ((List.range a.keys.size).any fun i =>
        (a.keys.extract (i + 1) a.keys.size).contains a.keys[i]!) = true ∧
    a.base = { stage := .rejected, keys := a.keys, writable := a.writable, before := a.before
               budget := a.budget, computeUnitsLeft := a.budget.unitLimit } := by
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
  rename_i lookedUp _
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hdup
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i nonce hage
  simp only [Except.ok.injEq] at h
  subst h
  exact ⟨⟨lookedUp, rfl⟩, rfl, hage, hdup, rfl⟩

/-! ## The advanced nonce account -/

/-- The nonce value an account holds is bytes 40 to 72 of its data. -/
theorem storedNonce_value {acct : Account} {a : Pubkey} {d : ByteArray}
    (h : storedNonce acct = some (a, d)) : d = acct.data.extract 40 72 := by
  unfold storedNonce at h
  simp only [] at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, _, _, rfl⟩ := h
  rfl

/-- An encoded initialised nonce state is 80 bytes with the nonce value at
bytes 40 to 72. -/
theorem encode_nonce_value (authority : Pubkey) (next : ByteArray) (fee : Nat) (hn : next.size = 32) :
    (System.NonceState.encode { version := 1, data := some (authority, next, fee) }).size = 80 ∧
    (System.NonceState.encode { version := 1, data := some (authority, next, fee) }).extract 40 72 = next := by
  simp only [System.NonceState.encode]
  have h4 : ∀ v, (storeLE (ByteArray.mk (Array.replicate 4 0)) 0 v 4).size = 4 := fun v => by
    rw [storeLE_size]; rfl
  have h8 : ∀ v, (storeLE (ByteArray.mk (Array.replicate 8 0)) 0 v 8).size = 8 := fun v => by
    rw [storeLE_size]; rfl
  refine ⟨by simp [ByteArray.size_append, h4, h8, authority.size_eq, hn], ?_⟩
  rw [ByteArray.extract_append]
  simp only [ByteArray.size_append, h4, authority.size_eq, hn]
  rw [ByteArray.extract_append_eq_right (by simp [ByteArray.size_append, h4, authority.size_eq])
    (by simp [ByteArray.size_append, h4, authority.size_eq, hn])]
  simp

/-- The data `nonceUse` prepares for the nonce account holds the next
durable nonce, which is not the value the transaction names. -/
theorem nonceUse_advanced {bank : Bank} {tx : Txn} {keys : Array Pubkey} {writable : Array Bool}
    {accounts : Array Account} {n : NonceInfo}
    (h : nonceUse bank tx keys writable accounts = some n)
    (hsize : (System.durableNonce (bank.blockhashQueue.back?.getD (ByteArray.empty, 0)).1).size = 32) :
    n.advancedData.extract 40 72 ≠ tx.recentBlockhash := by
  unfold nonceUse at h
  simp only [] at h
  split at h
  · contradiction
  rename_i hnext
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i acct _
  split at h
  · contradiction
  rename_i authority durable _
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨hsz, hval⟩ := encode_nonce_value authority _ (bank.blockhashQueue.back?.getD (ByteArray.empty, 0)).2 hsize
  simp only []
  rw [copySlice_prefix, ByteArray.extract_append, hval, hsz]
  simpa using hnext

/-- The nonce account is spent for `tx`: it does not hold the value `tx`
names as its blockhash (it holds another, or is no nonce account at all). -/
def NonceSpent (tx : Txn) (acct : Account) : Prop :=
  ∀ authority, storedNonce acct ≠ some (authority, tx.recentBlockhash)

/-- A transaction admitted on a durable nonce: the nonce account is one of
its static keys, the index is fixed by the transaction, and the bank's
account under that key holds the transaction's blockhash as its nonce. -/
theorem admitTxn_nonce {bank : Bank} {tx : Txn} {a : Admitted} {n : NonceInfo}
    (h : admitTxn bank tx = .ok a) (hn : a.nonce = some n) :
    ∃ key authority,
      tx.staticKeys[n.index]? = some key ∧
      (tx.instrs[0]?.bind (·.accounts[0]?)) = some n.index ∧
      storedNonce ((bank.account key).getD emptyAccount) = some (authority, tx.recentBlockhash) := by
  obtain ⟨⟨lookedUp, hkeys⟩, hbefore, hage, _, _⟩ := admitTxn_ok h
  rw [hn] at hage
  obtain ⟨acct, authority, hacct, hst, hlt, hidx, _⟩ := nonceUse_some (checkAge_nonce hage)
  have hkey : a.keys[n.index]? = tx.staticKeys[n.index]? := by
    rw [hkeys, Array.getElem?_append_left hlt]
  rw [hbefore, Array.getElem?_map, hkey] at hacct
  cases hk : tx.staticKeys[n.index]? with
  | none => simp [hk] at hacct
  | some key =>
    simp only [hk, Option.map_some, Option.some.injEq] at hacct
    exact ⟨key, authority, rfl, hidx, hacct ▸ hst⟩

/-- A durable nonce is used once: if `tx` was admitted on a nonce and the
nonce account is then spent, no bank in which it is spent admits `tx` on
that nonce again.  (`tx` could still be admitted as an ordinary transaction
if the value it names were also a recent blockhash; a durable nonce is a
hash of a blockhash, so that would be a hash collision.) -/
theorem nonce_single_use {bank bank' : Bank} {tx : Txn} {a a' : Admitted} {n : NonceInfo} {key : Pubkey}
    (h : admitTxn bank tx = .ok a) (hn : a.nonce = some n)
    (hkey : tx.staticKeys[n.index]? = some key)
    (hspent : NonceSpent tx ((bank'.account key).getD emptyAccount))
    (h' : admitTxn bank' tx = .ok a') : a'.nonce = none := by
  cases hn' : a'.nonce with
  | none => rfl
  | some n' =>
    obtain ⟨_, _, _, hidx, _⟩ := admitTxn_nonce h hn
    obtain ⟨key', authority', hkey', hidx', hst'⟩ := admitTxn_nonce h' hn'
    have : n'.index = n.index := by
      rw [hidx] at hidx'; exact (Option.some.inj hidx').symm
    rw [this, hkey] at hkey'
    cases hkey'
    exact absurd hst' (hspent authority')

/-- An account holding the advanced data is spent. -/
theorem advanced_spent {tx : Txn} {acct : Account}
    (h : acct.data.extract 40 72 ≠ tx.recentBlockhash) : NonceSpent tx acct := by
  intro authority hst
  exact h (storedNonce_value hst).symm

/-- An account that does not exist is spent. -/
theorem empty_spent (tx : Txn) : NonceSpent tx emptyAccount := by
  intro authority hst
  simp [storedNonce, emptyAccount] at hst

namespace SlotBank

theorem put_account_self (b : SlotBank) (key : Pubkey) (a : Account) :
    ((b.put key a).account key).getD emptyAccount = emptyAccount ∨
    ((b.put key a).account key).getD emptyAccount = a := by
  by_cases h : a.lamports = 0 <;> simp [put, h]

/-- Committing a failed transaction that used a durable nonce leaves the
nonce account either gone or holding the advanced data. -/
theorem commitAccounts_failed_nonce (b : SlotBank) (sigs : Nat) (o : TxnOutcome) (n : NonceInfo)
    (key : Pubkey) (acct : Account)
    (hstage : o.stage = .feesOnly ∨ o.stage = .executed) (herr : o.error.isNone = false)
    (hn : o.nonce = some n) (hk : o.keys[n.index]? = some key) (hb : o.before[n.index]? = some acct)
    (h0 : n.index ≠ 0 → o.keys[0]? ≠ some key) :
    ((b.commitAccounts sigs o).account key).getD emptyAccount = emptyAccount ∨
    (((b.commitAccounts sigs o).account key).getD emptyAccount).data = n.advancedData := by
  have main : ∀ b' : SlotBank,
      ((b'.put key { acct with data := n.advancedData
                               lamports := if n.index = 0 then o.feePayerLamports else acct.lamports }).account key).getD
          emptyAccount = emptyAccount ∨
      (((b'.put key { acct with data := n.advancedData
                                lamports := if n.index = 0 then o.feePayerLamports else acct.lamports }).account key).getD
          emptyAccount).data = n.advancedData := by
    intro b'
    rcases put_account_self b' key { acct with data := n.advancedData
                                               lamports := if n.index = 0 then o.feePayerLamports else acct.lamports } with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h])
  unfold commitAccounts
  rcases hstage with hs | hs <;> simp only [hs, herr, hn, hk, hb, Bool.false_eq_true, ite_false, Option.map_some,
    Option.some.injEq]
  all_goals
    by_cases hz : n.index = 0
    · simp only [hz, ite_true]
      simpa [hz] using main b
    · simp only [hz, ite_false]
      split
      · rename_i k0 a0 hk0 _
        have hne : key ≠ k0 := fun e => h0 hz (e ▸ hk0)
        rw [put_account_ne _ _ _ _ hne]
        simpa [hz] using main b
      · simpa [hz] using main b

end SlotBank

/-- The accounts of a transaction are distinct: the first differs from
every later one. -/
theorem keys_distinct0 (keys : Array Pubkey) (j : Nat) (key : Pubkey)
    (hdup : ¬ ((List.range keys.size).any fun i => (keys.extract (i + 1) keys.size).contains keys[i]!) = true)
    (hj : j ≠ 0) (hkj : keys[j]? = some key) : keys[0]? ≠ some key := by
  intro hk0
  apply hdup
  have hjlt : j < keys.size := by
    cases Nat.lt_or_ge j keys.size with
    | inl h => exact h
    | inr h => simp [Array.getElem?_eq_none h] at hkj
  rw [List.any_eq_true]
  refine ⟨0, by simp; omega, ?_⟩
  have h0 : keys[0]! = key := by simp [getElem!_def, hk0]
  rw [h0]
  apply Array.contains_eq_true_of_mem
  rw [Array.mem_extract_iff_getElem]
  refine ⟨j - 1, ?_, ?_⟩ <;> first | omega | skip
  obtain ⟨_, hv⟩ := Array.getElem?_eq_some_iff.mp hkj
  simp only [show 0 + 1 + (j - 1) = j by omega]
  exact hv

namespace SlotBank

/-- Cost accounting and the status cache do not touch accounts. -/
theorem commit_account_eq (b : SlotBank) (tx : Txn) (o : TxnOutcome) (h : o.stage ≠ .rejected) :
    (b.commit tx o).account = (b.commitAccounts tx.numSignatures o).account := by
  unfold commit
  simp only [h, ite_false]
  split
  · split <;> rfl
  · rfl

/-- The outcome of a transaction that is not rejected: that of executing
the admitted transaction, with the admitted keys and accounts, and the
nonce found at admission. -/
theorem executeTxn_shape {bank : Bank} {tx : Txn} {a : Admitted} (ha : admitTxn bank tx = .ok a)
    (hs : (executeTxn bank tx).stage ≠ .rejected) :
    executeTxn bank tx = { executeAdmitted bank tx a with
      keys := a.keys, before := a.before
      nonce := if (executeAdmitted bank tx a).stage = .rejected then none else a.nonce } := by
  generalize ho : executeTxn bank tx = o at hs
  unfold executeTxn at ho
  simp only [ha] at ho
  split at ho
  · subst ho; simp at hs
  · exact ho.symm

/-- The outcome of a transaction admitted on a durable nonce is about the
admitted accounts and carries the nonce unless it is rejected. -/
theorem executeTxn_nonce_shape {bank : Bank} {tx : Txn} {a : Admitted} {n : NonceInfo}
    (ha : admitTxn bank tx = .ok a) (hn : a.nonce = some n) :
    (executeTxn bank tx).keys = a.keys ∧ (executeTxn bank tx).before = a.before ∧
    ((executeTxn bank tx).stage ≠ .rejected → (executeTxn bank tx).nonce = some n) := by
  unfold executeTxn
  simp only [ha, hn, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false]
  refine ⟨trivial, trivial, ?_⟩
  intro hs
  split
  · rename_i h; exact absurd h hs
  · rfl

/-- A transaction that was admitted on a durable nonce and then failed
(its fee is paid, with or without running) leaves the nonce account spent:
committing it stores the advanced nonce.  `o` is the outcome of the
transaction.  `hsize` is the length of a SHA-256 digest, which is not
proved here. -/
theorem failed_nonce_txn_spent (b : SlotBank) (tx : Txn) (a : Admitted) (n : NonceInfo) (key : Pubkey)
    (o : TxnOutcome) (ho : executeTxn b.toBank tx = o)
    (ha : admitTxn b.toBank tx = .ok a) (hn : a.nonce = some n)
    (hkey : tx.staticKeys[n.index]? = some key)
    (hsize : (System.durableNonce (b.blockhashQueue.back?.getD (ByteArray.empty, 0)).1).size = 32)
    (hstage : o.stage = .feesOnly ∨ o.stage = .executed) (herr : o.error.isNone = false) :
    NonceSpent tx (((b.commit tx o).account key).getD emptyAccount) := by
  obtain ⟨⟨lookedUp, hkeys⟩, hbefore, hage, hdup, _⟩ := admitTxn_ok ha
  rw [hn] at hage
  have huse := checkAge_nonce hage
  obtain ⟨acct, authority, hacct, _, hlt, _, _⟩ := nonceUse_some huse
  have hadv := nonceUse_advanced huse hsize
  obtain ⟨hok, hob, hon⟩ := executeTxn_nonce_shape ha hn
  rw [ho] at hok hob hon
  have hnr : o.stage ≠ .rejected := by
    rcases hstage with h | h <;> simp [h]
  have hk : o.keys[n.index]? = some key := by
    rw [hok, hkeys, Array.getElem?_append_left hlt]; exact hkey
  have hb : o.before[n.index]? = some acct := by rw [hob]; exact hacct
  have h0 : n.index ≠ 0 → o.keys[0]? ≠ some key := by
    intro hz
    rw [hok]
    exact keys_distinct0 a.keys n.index key hdup hz (by rw [← hok]; exact hk)
  rw [commit_account_eq b tx o hnr]
  rcases commitAccounts_failed_nonce b tx.numSignatures o n key acct hstage herr (hon hnr) hk hb h0 with h | h
  · rw [h]; exact empty_spent tx
  · exact advanced_spent (by rw [h]; exact hadv)

/-- A durable nonce is not reused after a failed transaction: once `tx`,
admitted on a nonce, has failed and been committed, the resulting bank does
not admit `tx` on that nonce again. -/
theorem nonce_not_reused_after_failure (b : SlotBank) (tx : Txn) (a a' : Admitted) (n : NonceInfo)
    (key : Pubkey) (o : TxnOutcome) (ho : executeTxn b.toBank tx = o)
    (ha : admitTxn b.toBank tx = .ok a) (hn : a.nonce = some n)
    (hkey : tx.staticKeys[n.index]? = some key)
    (hsize : (System.durableNonce (b.blockhashQueue.back?.getD (ByteArray.empty, 0)).1).size = 32)
    (hstage : o.stage = .feesOnly ∨ o.stage = .executed) (herr : o.error.isNone = false)
    (ha' : admitTxn (b.commit tx o).toBank tx = .ok a') :
    a'.nonce = none := by
  have hspent := failed_nonce_txn_spent b tx a n key o ho ha hn hkey hsize hstage herr
  exact nonce_single_use (bank' := (b.commit tx o).toBank) ha hn hkey hspent ha'

end SlotBank

end Svm
