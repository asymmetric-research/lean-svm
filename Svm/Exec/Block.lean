import Svm.Exec.Runtime
import Svm.Exec.Commit
import Svm.Exec.Leaders
import Svm.Exec.EpochRewards
import Svm.Exec.Alpenglow
import Svm.Spec.WireBlock

namespace Svm.Exec

/-! ## Sysvars decoded once per block

`SlotBank.toBank` decodes every sysvar account for each transaction.  Between
transactions the sysvar accounts almost never change, so the fold keeps the
decoded cache together with the accounts it was decoded from and decodes again
only when one of them differs. -/

/-- The accounts `SlotBank.sysvars` decodes. -/
def sysvarAccounts (b : SlotBank) : List (Option Account) :=
  [Pubkey.sysvarClock, Pubkey.sysvarEpochRewards, Pubkey.sysvarEpochSchedule, Pubkey.sysvarLastRestartSlot,
    Pubkey.sysvarRecentBlockhashes, Pubkey.sysvarRent, Pubkey.sysvarSlotHashes, Pubkey.sysvarStakeHistory].map
    b.account

theorem sysvars_congr {b b' : SlotBank} (h : sysvarAccounts b = sysvarAccounts b') :
    b.sysvars = b'.sysvars := by
  simp only [sysvarAccounts, List.map_cons, List.map_nil, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  simp only [SlotBank.sysvars, List.foldl_cons, List.foldl_nil, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Equal accounts, checking first whether they are the same object. -/
def sameAccount : Option Account → Option Account → Bool
  | some a, some a' =>
    withPtrEq a a' (fun _ => decide (a.lamports = a'.lamports ∧ a.data = a'.data ∧ a.owner = a'.owner ∧
      a.executable = a'.executable)) (fun h => by subst h; simp)
  | none, none => true
  | _, _ => false

def sameAccounts : List (Option Account) → List (Option Account) → Bool
  | x :: xs, y :: ys => sameAccount x y && sameAccounts xs ys
  | [], [] => true
  | _, _ => false

theorem sameAccounts_eq : ∀ {xs ys : List (Option Account)}, sameAccounts xs ys = true → xs = ys
  | x :: xs, y :: ys, h => by
    simp only [sameAccounts, Bool.and_eq_true] at h
    rw [sameAccounts_eq h.2]
    congr 1
    match x, y, h.1 with
    | some ⟨_, _, _, _⟩, some ⟨_, _, _, _⟩, h1 =>
      simp only [sameAccount, withPtrEq, decide_eq_true_eq] at h1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      rfl
    | none, none, _ => rfl
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameAccounts] at h
  | _ :: _, [], h => by simp [sameAccounts] at h

/-- Decoded sysvars and the accounts they were decoded from. -/
structure SysvarMemo where
  accounts : List (Option Account)
  cache : SysvarCache

/-- The cache is what any bank with these sysvar accounts decodes. -/
def SysvarMemo.Valid (m : SysvarMemo) : Prop := ∀ b : SlotBank, sysvarAccounts b = m.accounts → m.cache = b.sysvars

/-- `b`'s sysvars, kept from `m` when `b`'s sysvar accounts are the ones `m` decoded. -/
def SysvarMemo.refresh (m : SysvarMemo) (b : SlotBank) : SysvarMemo :=
  let accounts := sysvarAccounts b
  if sameAccounts accounts m.accounts then m else ⟨accounts, b.sysvars⟩

theorem SysvarMemo.refresh_valid {m : SysvarMemo} (hm : m.Valid) (b : SlotBank) :
    (m.refresh b).Valid ∧ (m.refresh b).cache = b.sysvars := by
  unfold refresh
  dsimp only
  by_cases h : sameAccounts (sysvarAccounts b) m.accounts = true
  · simp only [h, ite_true]
    exact ⟨hm, hm b (sameAccounts_eq h)⟩
  · simp only [h, Bool.false_eq_true, ite_false]
    exact ⟨fun b' h => sysvars_congr h.symm, trivial⟩

/-- No sysvars decoded yet. -/
def SysvarMemo.empty : SysvarMemo := ⟨[], {}⟩

/-- No bank has no sysvar accounts, so the empty memo is never used. -/
theorem SysvarMemo.empty_valid : SysvarMemo.empty.Valid := by
  intro b h
  simp [sysvarAccounts, SysvarMemo.empty] at h

/-- The bank a transaction sees, with its sysvars decoded already. -/
def bankWith (b : SlotBank) (sysvars : SysvarCache) : Bank :=
  { features := b.features, slot := b.slot, sysvars, epochStakes := b.epochStakes
    blockhashQueue := b.blockhashQueue, account := b.account, parentAccount := b.parentAccount
    alreadyProcessed := b.isProcessed }

theorem bankWith_sysvars (b : SlotBank) : bankWith b b.sysvars = b.toBank := rfl

/-- The transaction fold uses a feature-matched program cache and decodes the
sysvars only when they change. The bank's finite delta already gives
bounded-depth reads after any number of writes. -/
private def runTxns (c : ProgramCache) (m : SysvarMemo) (b : SlotBank) :
    List Txn → BlockResult (SlotBank × List TxnOutcome)
  | [] => .ok (b, [])
  | tx :: rest => do
    let m := m.refresh b
    let o ← (Exec.executeTxn c (bankWith b m.cache) tx).mapError .gap
    let next ← (b.commit tx o).mapError .failed
    let (last, os) ← runTxns c m next rest
    return (last, o :: os)

private theorem runTxns_eq (c : ProgramCache) (txs : List Txn) :
    ∀ (m : SysvarMemo) (b : SlotBank), m.Valid → runTxns c m b txs = executeBlockTxns b txs := by
  induction txs with
  | nil => intro m b _; rfl
  | cons tx rest ih =>
    intro m b hm
    obtain ⟨hv, hc⟩ := m.refresh_valid hm b
    simp only [runTxns, executeBlockTxns, hc, bankWith_sysvars, Exec.executeTxn_eq]
    congr 1; funext o; congr 1; funext next
    rw [ih _ next hv]

def blockTxns (c : ProgramCache) (b : SlotBank) := runTxns (c.forFeatures b.features) .empty b

theorem blockTxns_eq (c : ProgramCache) : blockTxns c = executeBlockTxns := by
  funext b txs; exact runTxns_eq _ txs _ b SysvarMemo.empty_valid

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

end Svm.Exec
