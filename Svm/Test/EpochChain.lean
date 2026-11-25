import Svm.Harness.MainnetBlock
import Svm.Test.Basic

/-! Run a single initial bank through the reward boundary. No later block
context is loaded: the expected file contains only Firedancer observations. -/
open Svm Svm.Harness

namespace Svm.Test.EpochChain

/-- A footer writes the clock PDA even when neither the sparse context nor
any transaction mentions it. The next chained block must see that write. -/
private def checkSparseFooterWrite (ctx : ByteArray) (setup : BlockSetup) : IO Unit := do
  let some clock := Alpenglow.clockAddress | throw (IO.userError "missing clock PDA")
  unless !setup.captured.keys.contains clock && setup.txns.isEmpty do throw (IO.userError "expected a sparse, empty block")
  let time := 1000000000
  let block : Block := ⟨[], setup.poh, some {producerTimeNanos := time}⟩
  let o ← IO.ofExcept ((Exec.executeBlock setup.programs setup.bank block).mapError reprStr)
  let some leader := o.bank.leader | throw (IO.userError "missing leader")
  let le := SlotBank.le
  -- FDFOOT01 for a timestamp-only footer: no signers, post-accounts or validator tables.
  let side := "FDFOOT01".toUTF8 ++ le 8 setup.bank.slot ++ o.bankHash ++ o.bank.lthash ++
    le 8 o.bank.capitalization ++ le 1 1 ++ le 8 time ++ o.bankHash ++ le 1 1 ++
    SlotBank.zeros (1+7*8+1+2*8) ++ leader.vote.bytes ++ SlotBank.zeros (3*4+2)
  let st ← IO.ofExcept (MainnetBlock.chainStep none ctx side "SVMWIRE1".toUTF8)
  unless st.errs.isEmpty do throw (IO.userError s!"sparse footer replay: {st.errs}")
  unless st.chain.known.contains clock.bytes do throw (IO.userError "footer write lost between blocks")
  let some carried := st.chain.bank.account clock | throw (IO.userError "missing clock PDA after footer")
  unless carried.data == le 8 time && carried.lamports == Alpenglow.clockLamports do
    throw (IO.userError "stale clock PDA after footer")

/-- Votes 1/2 share a node and 2/3 share a BLS key: all three lose their ranks.
An ineligible row, on the other hand, cannot disqualify a candidate. -/
private def checkCertificateRanks : IO Unit := do
  let addr (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, rfl⟩
  let row (vote node bls : UInt8) : VoteStake :=
    { vote := addr vote, node := addr node, blsPubkey := some ⟨Array.replicate 48 bls⟩
      stake := 10, blockRevenueCollector := addr vote }
  let stakes := #[row 1 1 1, row 2 1 2, row 3 3 2, row 4 4 9, row 5 5 8,
                  { row 6 4 8 with stake := 0 }, { row 7 5 8 with blsPubkey := none }]
  unless (Alpenglow.ranked stakes).map (·.vote) == #[addr 5, addr 4] do
    throw (IO.userError "incorrect duplicate exclusion or BLS tie-break in certificate ranks")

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

/-- One collector is ineligible. Two votes pay the incinerator, whose
combined credit does not count towards the next capitalization budget. -/
private def checkVotePayments (bank : SlotBank) : IO Unit := do
  let key (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, rfl⟩
  let validator (vote collector : Pubkey) : Epoch.Validator :=
    { vote, collector, node := vote, stake := 1, blockRevenueCollector := vote, commission := 0
      pending := 0, credits := #[] }
  let self := key 11
  let ineligible := key 14
  let bank := {bank with features := .ofList [.custom_commission_collector]}
  let account := {emptyAccount with lamports := 50, owner := Pubkey.voteProgram}
  let bank := (bank.put self account).put ineligible account
  let bank := bank.put Pubkey.incinerator {emptyAccount with lamports := 1}
  let vs := #[validator self self, validator (key 12) ineligible, validator (key 13) Pubkey.incinerator,
              validator (key 15) Pubkey.incinerator]
  let votes := PubkeyMap.ofArray #[(self, 3), (key 12, 5), (key 13, 2), (key 15, 5)] id
  let payments := Epoch.payVotes bank vs votes
  let reversed := Epoch.payVotes bank vs.reverse votes
  for p in [payments, reversed] do
    unless p.distributed == 15 && p.credited == 3 && (p.bank.get self).lamports == 53 &&
        (p.bank.get ineligible).lamports == 50 && (p.bank.get Pubkey.incinerator).lamports == 8 do
      throw (IO.userError "vote distribution and capitalization credit disagree")
  unless payments.bank.lthash == reversed.bank.lthash && payments.bank.capitalization == reversed.bank.capitalization do
    throw (IO.userError "collector traversal order changed bank accounting")

/-- Repeated votes add their weights and keep their last snapshot value.
Addresses with the same prefix remain distinct. -/
private def checkVoteMaps : IO Unit := do
  let key (first last : UInt8) : Pubkey := ⟨⟨(Array.replicate 31 first).push last⟩, rfl⟩
  let a := key 3 1
  let b := key 3 2
  let c := key 1 1
  let rows := #[(a, 10), (b, 7), (c, 0), (a, 5)]
  let weights : Epoch.Weights := PubkeyMap.sumBy rows id
  let snapshot := PubkeyMap.ofArray rows id
  unless decide (weights.keys.Perm [a, b, c]) && weights.get? a == some 15 && snapshot.get? a == some 5 &&
      weights.get? b == some 7 && weights.get? c == some 0 && weights.get? (key 3 0) == none do
    throw (IO.userError "vote map lost a key, weight, or snapshot value")

/-- A zero-lamport payout can still have to write credits. It is distinct
from an omitted payout, including when the validator's weight is zero. -/
private def checkCreditUpdates (bank : SlotBank) : IO Unit := do
  let bank := { bank with features := .ofList [.block_revenue_sharing] }
  let stake : Epoch.Delegation := {
    key := Pubkey.zero, vote := Pubkey.voteProgram, amount := 10, activation := Epoch.u64Max
    deactivation := Epoch.u64Max, observed := 5, balance := Epoch.u64Max, size := 200 }
  let check (delegation : Epoch.Delegation) (total weight : Nat) (expected : Option (Nat × Nat × Nat)) := do
    let validator : Epoch.Validator := { (default : Epoch.Validator) with
      vote := stake.vote, credits := #[{ epoch := 1, credits := 7, prevCredits := 4 }], commission := 0, pending := 20 }
    let weights := PubkeyMap.ofArray #[(stake.vote, weight)] id
    let rewards := Epoch.calculate bank 1 total #[delegation] #[] weights #[validator] #[] #[]
    let actual := rewards.payouts.map fun payout => (payout.credits, payout.inflation, payout.blockFees)
    unless actual.toList == expected.toList do throw (IO.userError s!"expected {expected}, got {actual}")
  check stake 10 10 (some (7, 2, 20))
  check stake 10 0 (some (7, 0, 0))                         -- advance credits despite zero weight
  check { stake with observed := 9 } 10 0 (some (7, 0, 0))   -- vote credits rewound
  check { stake with activation := 2 } 10 10 none            -- inactive: keep old credits
  check { stake with activation := 2 } 0 10 (some (7, 0, 0)) -- no reward budget: record anyway
  check { stake with activation := 1 } 10 10 (some (7, 0, 0))

/-- With one epoch per year, the foundation share expires exactly when the
decaying rate hits its floor. These binary fractions incur no rounding. -/
private def checkGenesisInflation (bank : SlotBank) : IO Unit := do
  let params : Epoch.InflationParams := {
    initial := 0.5, terminal := 0.125, taper := 0.5, foundation := 0.25, foundationTerm := 2 }
  let bank := { bank with features := .ofList [], epochSchedule := { slotsPerEpoch := 32 }
                          slotParamsDefault := {}, epochInputs.genesisSlotsPerYear := some 32
                          epochInputs.inflation := some params }
  for (slot, expected) in [(0, 192), (32, 96), (64, 64), (96, 64)] do
    unless Epoch.budget { bank with slot } 512 == some expected do
      throw (IO.userError s!"incorrect genesis inflation budget at slot {slot}: expected {expected}")

/-- Replay the vector `Svm/Test/data/epoch/<name>.ctx` (`epoch` or `resume`). -/
def run (name : String) : IO Unit := do
  let raw ← IO.FS.readBinFile (← dataFile s!"epoch/{name}.ctx")
  let some input := Pb.decode raw | throw (IO.userError "bad context")
  let capture ← IO.ofExcept (BlockCapture.decode input)
  let setup ← IO.ofExcept (if name == "epoch" then capture.replaySetup else capture.fixtureSetup)
  if name == "epoch" then
    checkSparseFooterWrite raw setup
    checkCertificateRanks
    checkVoteMaps
    checkVotePayments setup.bank
    checkCreditUpdates setup.bank
    checkGenesisInflation setup.bank
  let rows ← IO.FS.lines (← dataFile s!"epoch/{name}.expected")
  unless rows.size == 4 do throw (IO.userError "expected four reference banks")
  let mut b := setup.bank
  let mut hash := b.parentBankHash
  for (row,i) in rows.zipIdx do
    let [slot,height,cap,distributed,active,expected] := row.splitOn " " | throw (IO.userError "bad oracle row")
    let s := slot.toNat!
    if i != 0 then b := b.child hash s
    let poh := if i == 0 then setup.poh else ByteArray.mk (Array.replicate 32 (UInt8.ofNat i))
    let o ← IO.ofExcept ((BlockTest.executeRuntimeFixture setup.programs b [] poh).mapError reprStr)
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

end Svm.Test.EpochChain
