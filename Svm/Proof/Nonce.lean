import Svm.Proof.Lib.Bytes
import Svm.Proof.Outcome
import Svm.Proof.StatusCache
import Svm.Proof.Lib.NonceState

/-!
# Durable nonces are used once

A transaction is admitted on a durable nonce only if the nonce account
stores the value the transaction names as its blockhash, and that value is
not the one the nonce would advance to.  So once the account stores
anything else, or stops being a nonce account, the same transaction is
rejected.
-/

namespace Svm

private theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  cases u; by_cases h : p <;> simp [guard, h, pure, failure]

/-- The instruction and account selected by a successful nonce check, together with
what it writes. Unpack the Option computation once for the three projections below. -/
private structure NonceUseWitness (bank : Bank) (tx : Txn) (writable : Array Bool)
    (accounts : Array Account) (n : NonceInfo) where
  ix : CompiledInstr
  acct : Account
  authority : Pubkey
  first : tx.instrs[0]? = some ix
  index : ix.accounts[0]? = some n.index
  program : tx.staticKeys[ix.programIdx]? = some Pubkey.systemProgram
  room : 4 ≤ ix.data.size
  tag : loadLE ix.data 0 4 = 4
  writableRef : writable.getD n.index false = true
  staticRef : n.index < tx.staticKeys.size
  account : accounts[n.index]? = some acct
  stored : storedNonce acct = some (authority, tx.recentBlockhash)
  fresh : System.durableNonce (bank.blockhashQueue.back?.getD (ByteArray.empty, 0)).1 ≠ tx.recentBlockhash
  advanced : let last := bank.blockhashQueue.back?.getD (ByteArray.empty, 0)
             let enc := System.NonceState.encode ⟨1, some (authority, System.durableNonce last.1, last.2)⟩
             n.advancedData = enc.copySlice 0 acct.data 0 enc.size

private theorem nonceUse_witness {bank tx keys writable accounts n} (h : nonceUse bank tx keys writable accounts = some n) :
    Nonempty (NonceUseWitness bank tx writable accounts n) := by
  simp only [nonceUse, bind, Option.bind_eq_some_iff, guard_some, exists_const, Prod.exists, Bool.and_eq_true,
    decide_eq_true_eq, pure, Option.some.injEq] at h
  obtain ⟨fresh, ix, first, i, idx, prog, room, tag, ⟨hw, hs⟩, acct, ha, auth, _, stored, rfl, _, _, rfl⟩ := h
  exact ⟨⟨ix, acct, auth, first, idx, prog, room, tag, hw, hs, ha, stored, fresh, rfl⟩⟩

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
  obtain ⟨w⟩ := nonceUse_witness h
  exact ⟨w.acct, w.authority, w.account, w.stored, w.staticRef, by simp [w.first, w.index], w.fresh⟩

/-- The first instruction of a transaction admitted on a nonce: a system
program instruction with the tag of `AdvanceNonceAccount`, whose first
account is the nonce account, which is writable. -/
theorem nonceUse_shape {bank : Bank} {tx : Txn} {keys : Array Pubkey} {writable : Array Bool}
    {accounts : Array Account} {n : NonceInfo}
    (h : nonceUse bank tx keys writable accounts = some n) :
    ∃ ix, tx.instrs[0]? = some ix ∧ ix.accounts[0]? = some n.index ∧
      tx.staticKeys[ix.programIdx]? = some Pubkey.systemProgram ∧
      4 ≤ ix.data.size ∧ loadLE ix.data 0 4 = 4 ∧ writable.getD n.index false = true := by
  obtain ⟨w⟩ := nonceUse_witness h
  exact ⟨w.ix, w.first, w.index, w.program, w.room, w.tag, w.writableRef⟩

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

/-- A transaction admitted on a durable nonce: the nonce is what
`nonceUse` found. -/
theorem Admitted.Facts.nonceUse_eq {bank : Bank} {tx : Txn} {a : Admitted} {n : NonceInfo}
    (f : a.Facts bank tx) (hn : a.nonce = some n) :
    nonceUse bank tx a.keys a.writable a.before = some n :=
  checkAge_nonce (hn ▸ f.age)

/-- Account and wire-layout facts for a decoded current, initialized nonce. -/
structure StoredNonceFacts (acct : Account) (nonce : ByteArray) : Prop where
  owner : acct.owner = Pubkey.systemProgram
  minSize : 80 ≤ acct.data.size
  version : loadLE acct.data 0 4 = 1
  kind : loadLE acct.data 4 4 = 1
  value : nonce = acct.data.extract 40 72

/-- Recover the wire fields from the System decoder's specification. -/
theorem storedNonce_bytes {acct : Account} {auth : Pubkey} {v : ByteArray}
    (h : storedNonce acct = some (auth, v)) : StoredNonceFacts acct v := by
  unfold storedNonce at h
  split at h <;> try contradiction
  rename_i live
  have ⟨_, owner⟩ : acct.lamports ≠ 0 ∧ acct.owner = Pubkey.systemProgram := by simpa using live
  split at h <;> try contradiction
  rename_i k hash fee hd
  cases h
  obtain ⟨sz, version, _, kind, value⟩ := System.NonceState.decode_data hd rfl
  exact { owner, minSize := sz, version := version.symm, kind, value }

/-- The nonce value an account holds is bytes 40 to 72 of its data. -/
theorem storedNonce_value {acct : Account} {a : Pubkey} {d : ByteArray}
    (h : storedNonce acct = some (a, d)) : d = acct.data.extract 40 72 :=
  (storedNonce_bytes h).value

/-- An encoded initialised nonce state is 80 bytes with the nonce value at
bytes 40 to 72. -/
theorem encode_nonce_value (authority : Pubkey) (next : ByteArray) (fee : Nat) (hn : next.size = 32) :
    (System.NonceState.encode { version := 1, data := some (authority, next, fee) }).size = 80 ∧
    (System.NonceState.encode { version := 1, data := some (authority, next, fee) }).extract 40 72 = next := by
  simp only [System.NonceState.encode_eq, System.NonceState.field]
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
  obtain ⟨w⟩ := nonceUse_witness h
  obtain ⟨hsz, hval⟩ := encode_nonce_value w.authority _ (bank.blockhashQueue.back?.getD (ByteArray.empty, 0)).2 hsize
  rw [w.advanced, copySlice_prefix, ByteArray.extract_append, hval, hsz]
  simpa using w.fresh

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
  have fa := admitTxn_facts h
  obtain ⟨acct, authority, hacct, hst, hlt, hidx, _⟩ := nonceUse_some (fa.nonceUse_eq hn)
  rw [fa.before, Array.getElem?_map, fa.key_static hlt] at hacct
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

/-- A transaction that was admitted on a durable nonce and then failed
(its fee is paid, with or without running) leaves the nonce account spent:
committing it stores the advanced nonce.  `o` is the outcome of the
transaction.  `hsize` is the length of a SHA-256 digest, which is not
proved here. -/
theorem failed_nonce_txn_spent (b : SlotBank) (tx : Txn) (a : Admitted) (n : NonceInfo) (key : Pubkey)
    (o : TxnOutcome) (ho : executeTxn b.toBank tx = .ok o)
    (ha : admitTxn b.toBank tx = .ok a) (hn : a.nonce = some n)
    (hkey : tx.staticKeys[n.index]? = some key)
    (hsize : (System.durableNonce (b.blockhashQueue.back?.getD (ByteArray.empty, 0)).1).size = 32)
    (hstage : o.stage = .feesOnly ∨ o.stage = .executed) (herr : o.error.isNone = false) :
    NonceSpent tx (((b.commitAccounts tx.numSignatures o).account key).getD emptyAccount) := by
  have fa := admitTxn_facts ha
  have huse := fa.nonceUse_eq hn
  obtain ⟨acct, authority, hacct, _, hlt, _, _⟩ := nonceUse_some huse
  have hadv := nonceUse_advanced huse hsize
  have hnr : o.stage ≠ .rejected := by
    rcases hstage with h | h <;> simp [h]
  have inc := executeTxn_included ha ho hnr
  have hk : o.keys[n.index]? = some key := by
    rw [inc.keys, fa.key_static hlt]; exact hkey
  have hb : o.before[n.index]? = some acct := by rw [inc.before]; exact hacct
  have h0 : n.index ≠ 0 → o.keys[0]? ≠ some key := by
    intro hz h0
    exact hz (getElem?_inj_of_nodup (by rw [inc.keys]; exact fa.nodup) hk h0)
  rcases commitAccounts_failed_nonce b tx.numSignatures o n key acct hstage herr (inc.nonce.trans hn) hk hb h0
    with h | h
  · rw [h]; exact empty_spent tx
  · exact advanced_spent (by rw [h]; exact hadv)

/-- A durable nonce is not reused after a failed transaction: once `tx`,
admitted on a nonce, has failed and been committed, the resulting bank does
not admit `tx` on that nonce again. -/
theorem nonce_not_reused_after_failure (b : SlotBank) (tx : Txn) (a a' : Admitted) (n : NonceInfo)
    (key : Pubkey) (o : TxnOutcome) (ho : executeTxn b.toBank tx = .ok o)
    (ha : admitTxn b.toBank tx = .ok a) (hn : a.nonce = some n)
    (hkey : tx.staticKeys[n.index]? = some key)
    (hsize : (System.durableNonce (b.blockhashQueue.back?.getD (ByteArray.empty, 0)).1).size = 32)
    (hstage : o.stage = .feesOnly ∨ o.stage = .executed) (herr : o.error.isNone = false)
    {next : SlotBank} (hc : b.commit tx o = .ok next) (ha' : admitTxn next.toBank tx = .ok a') :
    a'.nonce = none := by
  have hspent := failed_nonce_txn_spent b tx a n key o ho ha hn hkey hsize hstage herr
  exact nonce_single_use (bank' := next.toBank) ha hn hkey (by
    change NonceSpent tx ((next.account key).getD emptyAccount)
    rwa [commit_ok_accounts hc]) ha'

end SlotBank

end Svm
