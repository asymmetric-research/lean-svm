import Svm.Harness.BlockTest

/-! Run a single initial bank through the reward boundary. No later block
context is loaded: the expected file contains only Firedancer observations. -/
open Svm Svm.Harness

/-- At the boundary a reward can use the prior validator set at the same
time as a finalization certificate uses the new one. The budget for both
comes from the processing bank. -/
private def checkFooterEpochs (b : SlotBank) : IO Unit := do
  let some genesis := Vote.genesisCertificateAddress.bind Pubkey.ofBytes? | throw (IO.userError "missing migration PDA")
  let b := b.put genesis {emptyAccount with lamports := 1, data := SlotBank.le 8 0}
  let some budget := Alpenglow.rewardBudget b b.epoch | throw (IO.userError "missing current budget")
  let val (key : Pubkey) (n : Nat) : VoteStake :=
    {vote := key, node := key, stake := n, blockRevenueCollector := key, blsPubkey := some (SlotBank.zeros 48)}
  let old := val Pubkey.voteProgram 3
  let new := val Pubkey.systemProgram 7
  let b := {b with leaderStakes := #[new], epochInputs.previousLeaders := [(b.epoch-1,#[old])]}
  let footer : Footer := ⟨0,some ⟨b.slot-8,[0]⟩,some ⟨b.slot,[0]⟩⟩
  let .ok (some plan) := Alpenglow.plan b footer | throw (IO.userError "cross-epoch footer failed")
  let (some reward,some final) := (plan.reward,plan.final) | throw (IO.userError "missing certificate effects")
  unless reward.signers == [(old.vote,3)] && reward.totalStake == 3 && reward.maxReward == budget.1 &&
      final.signers == [new.vote] && plan.leaderVote == new.vote do throw (IO.userError "footer mixed epoch snapshots")

def main (args : List String) : IO Unit := do
  let [name,ctx] := args | throw (IO.userError "expected vector name and uncompressed initial block context")
  let some input := Pb.decode (← IO.FS.readBinFile ctx) | throw (IO.userError "bad context")
  let setup ← IO.ofExcept (BlockTest.setupCtx input (ownParent := name != "epoch"))
  let rows ← IO.FS.lines s!"scripts/epoch_vectors/{name}.expected"
  unless rows.size == 4 do throw (IO.userError "expected four reference banks")
  let mut b := setup.bank
  let mut hash := b.parentBankHash
  for (row,i) in rows.zipIdx do
    let [slot,height,cap,distributed,active,expected] := row.splitOn " " | throw (IO.userError "bad oracle row")
    let s := slot.toNat!
    if i != 0 then b := b.child hash s
    let poh := if i == 0 then setup.poh else ByteArray.mk (Array.replicate 32 (UInt8.ofNat i))
    let o ← IO.ofExcept ((Exec.executeBlock setup.programs b ⟨[],poh,none⟩).mapError reprStr)
    b := o.bank
    hash := o.bankHash
    let er := (b.get Pubkey.sysvarEpochRewards).data
    let activation := (b.get Feature.remove_runtime_float_ops.address).data
    if name == "epoch" then
      if i == 1 then checkFooterEpochs b
      unless activation.get! 0 == (if i == 0 then 0 else 1) &&
          b.features.active .remove_runtime_float_ops == (i != 0) &&
          b.features.activationSlot .remove_runtime_float_ops == setup.bank.slot+1 &&
          (i == 0 || loadLE activation 1 8 == setup.bank.slot+1) do
        throw (IO.userError s!"feature activation out of order at slot {s}")
    unless b.slot == s && b.epochInputs.height == some height.toNat! &&
        b.capitalization == cap.toNat! && loadLE er 72 8 == distributed.toNat! &&
        er.get! 80 == UInt8.ofNat active.toNat! && BlockTest.hex hash == expected do
      throw (IO.userError s!"slot {s}: cap {b.capitalization}, distributed {loadLE er 72 8}, active {er.get! 80}, bank hash {BlockTest.hex hash}; expected {row}")
  IO.println s!"Epoch chain ({name}): four Firedancer bank hashes, capitalization and reward sysvar matched"
