import Svm.Exec.Runtime
import Svm.Exec.Commit
import Svm.Exec.Leaders
import Svm.Exec.EpochRewards
import Svm.Exec.Alpenglow
import Svm.Spec.WireBlock

/-! Keep the slot's writes in a bounded array of buckets, with the initial
account function as fallback. `Stored.rebase_eq` uses the frame property
of a successful commit: no account outside its keys changes. This lets the
compiled fold flatten account reads without retaining all prior banks. -/

namespace Svm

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

/-- Rebase an actual successful commit onto the accumulated writes. -/
def Stored.rebase (base : Pubkey → Option Account) (w : Stored) (next : SlotBank) (keys : Array Pubkey) :
    Stored × SlotBank :=
  let w' := keys.foldl (fun t k => t.insert k (next.account k)) w
  (w', { next with account := w'.lookup base })

theorem Stored.rebase_eq {b next : SlotBank} {tx : Txn} {o : TxnOutcome} (hc : b.commit tx o = .ok next)
    (base : Pubkey → Option Account) (w : Stored) (hs : w.buckets.size = Stored.size)
    (h : b.account = w.lookup base) : (w.rebase base next o.keys).2 = next := by
  unfold rebase
  dsimp only
  congr 1
  funext k
  simp only [Stored.lookup, Stored.foldl_insert _ _ w hs]
  split
  · rfl
  · rename_i hk
    rw [SlotBank.commit_account b tx o k hk hc, h]
    rfl

/-- `executeBlockTxns` on a bank whose accounts are `w.lookup base`. -/
def executeBlockTxnsFlat (cache : Exec.ProgramCache) (base : Pubkey → Option Account) (w : Stored) (b : SlotBank) :
    List Txn → BlockResult (SlotBank × List TxnOutcome)
  | [] => .ok (b, [])
  | tx :: rest => do
    let o ← (Exec.executeTxn cache b.toBank tx).mapError .gap
    let b' ← (b.commit tx o).mapError .failed
    let (w, b') := w.rebase base b' o.keys
    let (b'', os) ← executeBlockTxnsFlat cache base w b' rest
    return (b'', o :: os)

theorem executeBlockTxnsFlat_eq (cache : Exec.ProgramCache) (base : Pubkey → Option Account) :
    ∀ (txs : List Txn) (w : Stored) (b : SlotBank), w.buckets.size = Stored.size →
      b.account = w.lookup base → executeBlockTxnsFlat cache base w b txs = executeBlockTxns b txs
  | [], _, _, _, _ => rfl
  | tx :: rest, w, b, hs, h => by
    simp only [executeBlockTxnsFlat, executeBlockTxns, Exec.executeTxn_eq]
    cases he : executeTxn b.toBank tx with
    | error g => rfl
    | ok o =>
      change ((b.commit tx o).mapError Halt.failed >>= _) = ((b.commit tx o).mapError Halt.failed >>= _)
      cases hc : b.commit tx o
      · rfl
      rename_i next
      simp only [Except.mapError, bind, Except.bind]
      let pair := w.rebase base next o.keys
      rw [executeBlockTxnsFlat_eq cache base rest pair.1 pair.2 (by simp only [pair, Stored.rebase, Stored.size_foldl_insert, hs]) rfl,
        Stored.rebase_eq hc base w hs h]

namespace Exec

def blockTxns (c : ProgramCache) (b : SlotBank) (txs : List Txn) :=
  executeBlockTxnsFlat (c.forFeatures b.features) b.account .empty b txs

theorem blockTxns_eq (c : ProgramCache) : blockTxns c = executeBlockTxns := by
  funext b txs
  unfold blockTxns
  refine executeBlockTxnsFlat_eq _ b.account txs .empty b (by simp [Stored.empty]) ?_
  funext k
  simp [Stored.lookup, Stored.get?_empty]

private def block (c : ProgramCache) : Refinement Svm.executeBlock :=
  ⟨_, by delta Svm.executeBlock; rw [← blockTxns_eq c]⟩

def executeBlock (c : ProgramCache) := (block c).val

theorem executeBlock_eq (c : ProgramCache) : Exec.executeBlock c = Svm.executeBlock := (block c).property

/-- The second phase of `Svm.executeWireBlock`, using replay's program cache. -/
def executeVerifiedBlock {rs} (c : ProgramCache) (bank : SlotBank) (vs : Wire.VerifiedPackets rs)
    (blockhash : ByteArray) (footer : Option Footer) :=
  Exec.executeBlock c bank ⟨vs.txns, blockhash, footer⟩

theorem executeVerifiedBlock_eq {rs} (c : ProgramCache) :
    @Exec.executeVerifiedBlock rs c = @Svm.executeVerifiedBlock rs := by
  funext bank vs blockhash footer
  simp only [executeVerifiedBlock, executeBlock_eq, Svm.executeVerifiedBlock]

/-- Checked replay may interpose dump consistency checks and reuse this batch.
No assumption about its origin or the cache is needed for the equality. -/
theorem wireBlock_eq_verified {rs} (c : ProgramCache) (bank : SlotBank) (vs : Wire.VerifiedPackets rs)
    (hash : ByteArray) (footer : Option Footer) :
    Svm.executeWireBlock bank ⟨rs, hash, footer⟩ =
      (Exec.executeVerifiedBlock c bank vs hash footer).mapError .ofExecution := by
  rw [executeVerifiedBlock_eq]
  exact Svm.executeWireBlock_of_verified (vs.verifyPackets_eq 0)

/-- A successful step publishes a history for its successor. It is not a
field of the bank; a rejected block or modelling gap publishes nothing. -/
def executeBlockCarrying (old : Option ProgramHistory) (seed : ProgramCache)
    (bank : SlotBank) (blk : Block) : BlockResult (BlockOutcome × ProgramHistory) := do
  let b ← bank.prepareBlock
  let (cache, next) := ProgramHistory.select old seed b.features
  let (b, results) ← blockTxns cache b blk.txns
  let b ← b.applyFooter blk.footer
  let some (b, bankHash) := b.finalize blk.blockhash | throw (.failed .finalize)
  return (⟨b, bankHash, results⟩, next)

theorem executeBlockCarrying_eq (old seed bank blk) :
    (executeBlockCarrying old seed bank blk).map Prod.fst = Svm.executeBlock bank blk := by
  unfold executeBlockCarrying Svm.executeBlock
  simp only [blockTxns_eq, bind, Except.bind]
  cases bank.prepareBlock with
  | error => rfl
  | ok b =>
    simp only
    cases executeBlockTxns b blk.txns with
    | error => rfl
    | ok pair =>
      obtain ⟨b', rs⟩ := pair
      simp only
      cases b'.applyFooter blk.footer with
      | error => rfl
      | ok b'' => simp only; cases b''.finalize blk.blockhash <;> rfl

def executeVerifiedCarrying {rs} (old : Option ProgramHistory) (seed : ProgramCache)
    (bank : SlotBank) (vs : Wire.VerifiedPackets rs) (hash : ByteArray) (footer : Option Footer) :=
  executeBlockCarrying old seed bank ⟨vs.txns, hash, footer⟩

theorem executeVerifiedCarrying_eq {rs} (old seed bank) (vs : Wire.VerifiedPackets rs) (hash footer) :
    (executeVerifiedCarrying old seed bank vs hash footer).map Prod.fst =
      Svm.executeVerifiedBlock bank vs hash footer :=
  executeBlockCarrying_eq ..

theorem wireBlock_eq_carrying {rs} (old seed bank) (vs : Wire.VerifiedPackets rs) (hash footer) :
    Svm.executeWireBlock bank ⟨rs, hash, footer⟩ =
      ((executeVerifiedCarrying old seed bank vs hash footer).map Prod.fst).mapError .ofExecution := by
  rw [executeVerifiedCarrying_eq]
  exact Svm.executeWireBlock_of_verified (vs.verifyPackets_eq 0)

def blockFast (b : SlotBank) := Exec.executeBlock ⟨b.features, {}⟩ b

@[csimp] theorem executeBlock_eq_fast : Svm.executeBlock = blockFast := by
  funext b
  simp only [blockFast, executeBlock_eq]

def executeBlocks (cache : ProgramCache) (b : SlotBank) (bankHash : ByteArray) :
    List (Nat × Block) → BlockResult (List BlockOutcome)
  | [] => .ok []
  | (slot, blk) :: rest => do
    let c := b.child bankHash slot
    let o ← Exec.executeBlock cache c blk
    let os ← executeBlocks cache o.bank o.bankHash rest
    return o :: os

theorem executeBlocks_eq (c : ProgramCache) : Exec.executeBlocks c = Svm.executeBlocks := by
  funext b h blocks
  induction blocks generalizing b h with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨slot, blk⟩ := p
    simp only [Exec.executeBlocks, Svm.executeBlocks, executeBlock_eq, ih]

def chainFast (b : SlotBank) := Exec.executeBlocks ⟨b.features, {}⟩ b

@[csimp] theorem executeBlocks_eq_fast : Svm.executeBlocks = chainFast := by
  funext b
  simp only [chainFast, executeBlocks_eq]

def blockTxnsFast (b : SlotBank) := blockTxns ⟨b.features, {}⟩ b

@[csimp] theorem executeBlockTxns_eq_fast : @executeBlockTxns = @blockTxnsFast := by
  funext b
  simp only [blockTxnsFast, blockTxns_eq]

end Exec
end Svm
