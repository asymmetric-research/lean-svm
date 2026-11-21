import Svm.Exec.Runtime
import Svm.Exec.Commit
import Svm.Exec.Leaders
import Svm.Exec.EpochRewards
import Svm.Exec.Alpenglow
import Svm.Spec.WireBlock

namespace Svm.Exec

/-- The transaction fold uses a feature-matched program cache. The bank's
finite delta already gives bounded-depth reads after any number of writes. -/
private def runTxns (c : ProgramCache) (b : SlotBank) : List Txn → BlockResult (SlotBank × List TxnOutcome)
  | [] => .ok (b, [])
  | tx :: rest => do
    let o ← (Exec.executeTxn c b.toBank tx).mapError .gap
    let next ← (b.commit tx o).mapError .failed
    let (last, os) ← runTxns c next rest
    return (last, o :: os)

private theorem runTxns_eq (c : ProgramCache) (b : SlotBank) (txs : List Txn) :
    runTxns c b txs = executeBlockTxns b txs := by
  induction txs generalizing b with
  | nil => rfl
  | cons tx rest ih => simp only [runTxns, executeBlockTxns, Exec.executeTxn_eq, ih]

def blockTxns (c : ProgramCache) (b : SlotBank) := runTxns (c.forFeatures b.features) b

theorem blockTxns_eq (c : ProgramCache) : blockTxns c = executeBlockTxns := by
  funext b txs; exact runTxns_eq ..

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
