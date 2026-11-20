import Svm.Spec.Block

/-!
# The transactions of a block

`executeBlockTxns` runs a block's transactions in order, each on the bank
the previous one left.  It is the specification.  The compiled code is
`executeBlockTxnsFast`, proved equal to it (`executeBlockTxns_eq_fast`, a
`@[csimp]` lemma): every commit wraps the bank's account function in one
more closure per stored account, so on a long block a lookup walks back
through all earlier writes.  The fast version keeps the accounts stored so
far in a table (`Stored`, 4096 buckets chosen by a key's first bytes) over
the accounts of the first bank instead.  That it is
the same bank rests on a commit changing no account the transaction does
not name (`SlotBank.commit_account`).
-/

namespace Svm

/-- Each transaction runs on the previous one's committed bank. The first
inclusion error ends the block without a bank or a list of partial results. -/
def executeBlockTxns (b : SlotBank) : List Txn → Except BlockError (SlotBank × List TxnOutcome)
  | [] => .ok (b, [])
  | tx :: rest => do
    let o := executeTxn b.toBank tx
    let next ← b.commit tx o
    let (last, os) ← executeBlockTxns next rest
    return (last, o :: os)

/-- Decompose a successful run without assuming that a failed step has a bank. -/
theorem executeBlockTxns_cons_ok {b last : SlotBank} {tx : Txn} {rest : List Txn} {os : List TxnOutcome}
    (h : executeBlockTxns b (tx :: rest) = .ok (last, os)) :
    ∃ next tail, b.commit tx (executeTxn b.toBank tx) = .ok next ∧
      executeBlockTxns next rest = .ok (last, tail) ∧ os = executeTxn b.toBank tx :: tail := by
  cases hc : b.commit tx (executeTxn b.toBank tx) with
  | error e => simp [executeBlockTxns, hc, bind, Except.bind] at h
  | ok next =>
    cases hr : executeBlockTxns next rest with
    | error e => simp [executeBlockTxns, hc, hr, bind, Except.bind] at h
    | ok p =>
      obtain ⟨bank, tail⟩ := p
      simp [executeBlockTxns, hc, hr, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨next, tail, rfl, hr, rfl⟩

namespace SlotBank

theorem put_account_ne (b : SlotBank) (key k : Pubkey) (a : Account) (h : k ≠ key) :
    (b.put key a).account k = b.account k := by
  simp [put, h]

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
    · exact foldl_commitStep_account o k (fun i hi _ => hk (Array.mem_of_getElem? hi)) _ b
    · exact rollback_account b o k (fun h0 => hne 0 k h0 rfl) (fun n _ hn => hne n.index k hn rfl)

theorem commit_ok_not_rejected {b next : SlotBank} {tx : Txn} {o : TxnOutcome}
    (hc : b.commit tx o = .ok next) : o.stage ≠ .rejected := by
  intro h
  simp [commit, h] at hc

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

/-! ## The compiled fold -/

/-- The accounts stored so far (`none`: deleted), in buckets chosen by a
key's first bytes; a key is in a bucket at most once. -/
structure Stored where
  buckets : Array (List (Pubkey × Option Account))

namespace Stored

def size : Nat := 4096

def empty : Stored := ⟨Array.replicate size []⟩

/-- The bucket of a key: its first byte and the high half of its second. -/
def bucket (k : Pubkey) : Nat := (k.bytes.get! 0).toNat * 16 + (k.bytes.get! 1).toNat / 16

def get? (w : Stored) (k : Pubkey) : Option (Option Account) := ((w.buckets[bucket k]?).getD []).lookup k

def insert (w : Stored) (k : Pubkey) (v : Option Account) : Stored :=
  ⟨w.buckets.modify (bucket k) fun l => (k, v) :: l.filter (·.1 != k)⟩

/-- An account: as stored so far, or as in `base`. -/
def lookup (w : Stored) (base : Pubkey → Option Account) (k : Pubkey) : Option Account :=
  (w.get? k).getD (base k)

theorem bucket_lt (k : Pubkey) : bucket k < size := by
  unfold bucket size
  have h0 := (k.bytes.get! 0).toNat_lt
  have h1 := (k.bytes.get! 1).toNat_lt
  omega

theorem size_insert (w : Stored) (k : Pubkey) (v : Option Account) :
    (w.insert k v).buckets.size = w.buckets.size := Array.size_modify

theorem lookup_filter (l : List (Pubkey × Option Account)) {k k' : Pubkey} (h : k ≠ k') :
    (l.filter (·.1 != k)).lookup k' = l.lookup k' := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, v⟩ := p
    have hk' : (k' == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    by_cases ha : a = k
    · subst ha
      rw [List.filter_cons_of_neg (by simp), ih, List.lookup_cons, hk']
    · rw [List.filter_cons_of_pos (by simpa using ha), List.lookup_cons, List.lookup_cons, ih]

theorem get?_insert (w : Stored) (hs : w.buckets.size = size) (k k' : Pubkey) (v : Option Account) :
    (w.insert k v).get? k' = if k = k' then some v else w.get? k' := by
  unfold get? insert
  simp only [Array.getElem?_modify]
  by_cases hk : k = k'
  · subst hk
    have hlt : bucket k < w.buckets.size := hs ▸ bucket_lt k
    simp [Array.getElem?_eq_getElem hlt]
  · simp only [hk, ite_false]
    split
    · rename_i hb
      rw [← hb]
      cases w.buckets[bucket k]? with
      | none => rfl
      | some l =>
        simp only [Option.map_some, Option.getD_some, List.lookup_cons, lookup_filter l hk]
        rw [beq_eq_false_iff_ne.mpr (Ne.symm hk)]
    · rfl

theorem get?_empty (k : Pubkey) : empty.get? k = none := by
  simp [get?, empty, bucket_lt]

theorem foldl_insert (keys : Array Pubkey) (f : Pubkey → Option Account) (w : Stored)
    (hs : w.buckets.size = size) (k : Pubkey) :
    (keys.foldl (fun w k => w.insert k (f k)) w).get? k = if k ∈ keys then some (f k) else w.get? k := by
  rw [← Array.foldl_toList]
  simp only [← Array.mem_toList_iff]
  induction keys.toList generalizing w with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih _ (by rw [size_insert, hs]), get?_insert w hs]
    by_cases hk : k ∈ l
    · simp [hk]
    · by_cases ha : a = k
      · subst ha; simp
      · simp [hk, ha, Ne.symm ha]

theorem size_foldl_insert (keys : Array Pubkey) (f : Pubkey → Option Account) (w : Stored) :
    (keys.foldl (fun w k => w.insert k (f k)) w).buckets.size = w.buckets.size := by
  rw [← Array.foldl_toList]
  induction keys.toList generalizing w with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, size_insert]

end Stored

/-- `executeBlockTxns` on a bank whose accounts are `w.lookup base`. -/
def executeBlockTxnsFlat (base : Pubkey → Option Account) (w : Stored) (b : SlotBank) :
    List Txn → Except BlockError (SlotBank × List TxnOutcome)
  | [] => .ok (b, [])
  | tx :: rest => do
    let o := executeTxn b.toBank tx
    let b' ← b.commit tx o
    let w := o.keys.foldl (fun w k => w.insert k (b'.account k)) w
    let (b'', os) ← executeBlockTxnsFlat base w { b' with account := w.lookup base } rest
    return (b'', o :: os)

def executeBlockTxnsFast (b : SlotBank) (txs : List Txn) : Except BlockError (SlotBank × List TxnOutcome) :=
  executeBlockTxnsFlat b.account .empty b txs

theorem executeBlockTxnsFlat_eq (base : Pubkey → Option Account) :
    ∀ (txs : List Txn) (w : Stored) (b : SlotBank), w.buckets.size = Stored.size →
      b.account = w.lookup base → executeBlockTxnsFlat base w b txs = executeBlockTxns b txs
  | [], _, _, _, _ => rfl
  | tx :: rest, w, b, hs, h => by
    simp only [executeBlockTxnsFlat, executeBlockTxns]
    let o := executeTxn b.toBank tx
    change (b.commit tx o >>= _) = (b.commit tx o >>= _)
    cases hc : b.commit tx o
    · rfl
    rename_i next
    simp only [bind, Except.bind]
    let w' := o.keys.foldl (fun w k => w.insert k (next.account k)) w
    have hacc : w'.lookup base = next.account := by
      funext k
      simp only [w', Stored.lookup, Stored.foldl_insert _ _ w hs]
      split
      · rfl
      · rename_i hk
        rw [SlotBank.commit_account b tx o k hk hc, h]
        rfl
    have hb : ({ next with account := w'.lookup base } : SlotBank) = next := by
      rw [hacc]
    rw [executeBlockTxnsFlat_eq base rest w' _ (by rw [Stored.size_foldl_insert, hs]) rfl, hb]

@[csimp] theorem executeBlockTxns_eq_fast : @executeBlockTxns = @executeBlockTxnsFast := by
  funext b txs
  refine (executeBlockTxnsFlat_eq b.account txs .empty b (by simp [Stored.empty]) ?_).symm
  funext k
  simp [Stored.lookup, Stored.get?_empty]

end Svm
