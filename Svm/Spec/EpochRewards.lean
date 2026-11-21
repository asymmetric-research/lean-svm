import Svm.Spec.EpochInflation

namespace Svm.Epoch

def maxValidators : Nat := 2_000
def basisPointsPerUnit : Nat := 10_000
private def maxRewardPartitions : Nat := 43_200

/-- SIMD-0118 describes "seeding" SipHash with the parent blockhash.
`fd_stake_rewards_init` uses zero SipHash keys and feeds the blockhash as
the first 32 message bytes, followed by the stake address at insertion. -/
def partition (hash : ByteArray) (key : Pubkey) (count : Nat) : Nat := Id.run do
  if count == 1 then return 0
  let rot (word bits : UInt64) := (word <<< bits) ||| (word >>> (64 - bits))
  let round := fun (v0 v1 v2 v3 : UInt64) =>
    let v0 := v0 + v1
    let v1 := rot v1 13 ^^^ v0
    let v0 := rot v0 32
    let v2 := v2 + v3
    let v3 := rot v3 16 ^^^ v2
    let v0 := v0 + v3
    let v3 := rot v3 21 ^^^ v0
    let v2 := v2 + v1
    (v0, rot v1 17 ^^^ v2, rot v2 32, v3)
  let mut state : UInt64 × UInt64 × UInt64 × UInt64 :=
    (0x736f6d6570736575, 0x646f72616e646f6d, 0x6c7967656e657261, 0x7465646279746573)
  let input := hash ++ key.bytes
  let words := (Array.range 8).map fun index => UInt64.ofNat (loadLE input (8 * index) 8)
  for word in words.push 0x4000000000000000 do
    let (v0, v1, v2, v3) := state
    let (v0, v1, v2, v3) := round v0 v1 v2 (v3 ^^^ word)
    state := (v0 ^^^ word, v1, v2, v3)
  let (v0, v1, v2, v3) := state
  state := (v0, v1, v2 ^^^ 255, v3)
  for _ in [:3] do
    let (v0, v1, v2, v3) := state
    state := round v0 v1 v2 v3
  let (v0, v1, v2, v3) := state
  return (v0 ^^^ v1 ^^^ v2 ^^^ v3).toNat * count / 2 ^ 64

def partitionPlan (payouts : Array Payout) (hash : ByteArray) (count : Nat) : Array (Array Payout) :=
  payouts.foldl (fun partitions payout => partitions.modify (partition hash payout.key count) (·.push payout))
    (Array.replicate count #[])

def pda (seed : String) : Option Pubkey := do
  Pubkey.ofBytes? (← (List.range 256).reverse.findSome? fun bump =>
    derivePda Vote.alpenglowFeatureId #[seed.toUTF8] (some (UInt8.ofNat bump)))

def weightsAddress := pda "reward_epoch_delegated_stakes"
def inflationAddress := pda "vote_reward_account"

def lookupValidator (validators : Array Validator) (key : Pubkey) := validators.find? (·.vote == key)

def delegations (bank : SlotBank) : Option (Array Delegation) := do
  return (← bank.epochInputs.stakeKeys).filterMap fun key => (bank.account key).bind (delegation? key)

def rateEpoch (bank : SlotBank) :=
  if bank.features.active .reduce_stake_warmup_cooldown then
    bank.epochSchedule.epochOf (bank.features.activationSlot .reduce_stake_warmup_cooldown)
  else u64Max

/-- Epoch accumulators, bucketed on the first byte. Lookups always compare
the complete vote address. Iteration order is not used for ranking. -/
structure Weights where
  buckets : Array (List (ByteArray × Nat)) := Array.replicate 256 []

namespace Weights
def get? (weights : Weights) (key : ByteArray) : Option Nat :=
  ((weights.buckets[(key.get! 0).toNat]!).find? (·.1 == key)).map Prod.snd
def contains (weights : Weights) (key : ByteArray) := (weights.get? key).isSome
def getD (weights : Weights) (key : ByteArray) (fallback : Nat) := (weights.get? key).getD fallback
def insert (weights : Weights) (key : ByteArray) (value : Nat) : Weights :=
  let bucket := (key.get! 0).toNat
  ⟨weights.buckets.modify bucket fun entries => (key, value) :: entries.filter (·.1 != key)⟩
def entries (weights : Weights) := weights.buckets.toList.flatten
end Weights

abbrev VoteLookup := Pubkey → Option Validator

/-- Index this snapshot by vote address; a later duplicate replaces an earlier one. -/
def indexedVotes (validators : Array Validator) : VoteLookup :=
  let indices := validators.zipIdx.foldl (fun (index : Weights) (validator, pos) =>
    index.insert validator.vote.bytes pos) {}
  fun key => (indices.get? key.bytes).bind fun pos => validators[pos]?

def readWeights (bank : SlotBank) (epoch : Nat) : Option Weights := do
  let account ← bank.account (← weightsAddress)
  let count := loadLE account.data 8 8
  guard (account.owner == Pubkey.systemProgram && loadLE account.data 0 8 == epoch &&
    count ≤ maxValidators && account.data.size == 16 + 40 * count)
  let mut weights : Weights := {}
  for index in [:count] do
    let offset := 16 + 40 * index
    let key := account.data.extract offset (offset + 32)
    guard (!weights.contains key)
    weights := weights.insert key (loadLE account.data (offset + 32) 8)
  return weights

structure Rewards where
  payouts : Array Payout := #[]
  votes : Weights := {}

private inductive CreditUpdate where
  | unchanged
  /-- Write the observed credits, even if the stake earned no lamports. -/
  | record (observed inflation : Nat)

private def creditUpdate (stake : Delegation) (validator : Validator) (rewarded total weight : Nat)
    (stakeStatus : Status) : CreditUpdate := Id.run do
  let latest := validator.credits.back?
  let lastCredits := (latest.map (·.credits)).getD 0
  if lastCredits < stake.observed then return .record lastCredits 0

  let creditOnly := total == 0 || stake.activation == rewarded
  if let some entry := latest then
    if entry.epoch == rewarded && lastCredits > stake.observed then
      if creditOnly then return .record lastCredits 0
      if stakeStatus.effective == 0 && stakeStatus.activating == 0 then return .unchanged
      if weight == 0 then return .record lastCredits 0
      let earned := lastCredits - max stake.observed entry.prevCredits
      return .record lastCredits (earned * stakeStatus.effective / weight)
  return if creditOnly then .record stake.observed 0 else .unchanged

private structure DelegationReward where
  payout : Payout
  voteReward : Nat

private def calculateOne (bank : SlotBank) (rewarded total : Nat) (stake : Delegation)
    (stakeHistory : Array Entry) (weights : Weights) (currentVote olderVote oldestVote : VoteLookup) :
    Option DelegationReward := do
  let stakeStatus := status stake rewarded (rateEpoch bank) stakeHistory
  let inactive := stakeStatus.effective == 0 && stakeStatus.activating == 0
  -- SIMD-0599: exclude inactive delegations before constructing payout partitions.
  if bank.features.active .remove_inactive_stakes && inactive then none
  let needsRentAdjustment := !inactive && stake.amount > stake.balance - bank.rentExempt stake.size
  let weight := weights.getD stake.vote.bytes 0
  let validator := currentVote stake.vote
  let pending := (validator.map (·.pending)).getD 0
  -- SIMD-0123 distributes the validator's pending block revenue by effective stake.
  let fees := if bank.features.active .block_revenue_sharing && weight != 0 then
      min pending (pending * stakeStatus.effective / weight) else 0
  let withoutCreditUpdate : Option DelegationReward := do
    guard (fees != 0 || needsRentAdjustment)
    return ⟨⟨stake.key, stake.observed, 0, fees⟩, 0⟩
  let some vote := validator | withoutCreditUpdate
  let .record observed inflation := creditUpdate stake vote rewarded total weight stakeStatus | withoutCreditUpdate

  -- SIMD-0249: use the oldest applicable snapshot, falling forward if the vote is absent.
  let source := if bank.features.active .delay_commission_updates then
      ((oldestVote stake.vote).orElse fun _ => olderVote stake.vote).getD vote else vote
  let commission := min basisPointsPerUnit source.commission
  -- SIMD-0291 specifies flooring both portions separately. Firedancer
  -- `fd_vote_commission_split_preserve_lamports` and Agave
  -- `commission_split_preserve_lamports` floor the staker's share and
  -- give the remainder to the voter, so the split loses no lamports.
  let stakerShare := inflation * (basisPointsPerUnit - commission) / basisPointsPerUnit
  return ⟨⟨stake.key, observed, stakerShare, fees⟩, inflation - stakerShare⟩

/-- Shared traversal: the executable refinement supplies materialized vote indexes. -/
def calculateWithVotes (bank : SlotBank) (rewarded total : Nat) (stakes : Array Delegation)
    (stakeHistory : Array Entry) (weights : Weights) (currentVote olderVote oldestVote : VoteLookup) : Rewards := Id.run do
  let mut rewards : Rewards := {}
  for stake in stakes do
    let some reward := calculateOne bank rewarded total stake stakeHistory weights currentVote olderVote oldestVote
      | continue
    rewards := { payouts := rewards.payouts.push reward.payout
                 votes := rewards.votes.insert stake.vote.bytes (rewards.votes.getD stake.vote.bytes 0 + reward.voteReward) }
  return rewards

def calculate (bank : SlotBank) (rewarded total : Nat) (stakes : Array Delegation) (stakeHistory : Array Entry)
    (weights : Weights) (current older oldest : Array Validator) : Rewards :=
  calculateWithVotes bank rewarded total stakes stakeHistory weights
    (indexedVotes current) (indexedVotes older) (indexedVotes oldest)

/-- SIMD-0118 distributes one partition per block height, not per slot.
Resuming an active sysvar needs the epoch-credit and commission snapshots;
never derive them from a vote account after the boundary. -/
def distribute (bank : SlotBank) : Except Gap SlotBank := do
  let sysvarKey := Pubkey.sysvarEpochRewards
  let data := (bank.get sysvarKey).data
  let some rewards := EpochRewardsSysvar.decode data | return bank
  if !rewards.active then return bank
  let some height := bank.epochInputs.height | throw .partitionedRewards
  let start := rewards.distributionStartHeight
  let count := rewards.partitionCount
  if count == 0 || count > maxRewardPartitions || start + count > u64Max then return bank
  let rewarded := bank.epoch - 1
  let mut next := bank
  if height < start + count then
    let plan ← match bank.epochInputs.plan with
      | some plan => pure plan
      | none => do
        let some stakes := delegations bank | throw .partitionedRewards
        let some weights := readWeights bank rewarded | throw .partitionedRewards
        let some stakeHistory := history (bank.get Pubkey.sysvarStakeHistory).data | throw .partitionedRewards
        let snapshots := bank.epochInputs
        let calculated := calculate bank rewarded rewards.totalRewards stakes stakeHistory weights
          snapshots.t1 snapshots.t2 snapshots.t3
        pure (partitionPlan calculated.payouts rewards.parentBlockhash count)
    next := { next with epochInputs.plan := some plan }
    if height < start then return next
    let some payouts := plan[height - start]? | throw .partitionedRewards
    let mut paid := 0
    let mut fees := 0
    for payout in payouts do
      paid := paid + payout.inflation
      fees := fees + payout.blockFees
      let account := next.get payout.key
      let some stake := delegation? payout.key account | continue
      let balance := account.lamports + payout.inflation + payout.blockFees
      if balance > u64Max then throw .partitionedRewards
      let amount := min u64Max (stake.amount + payout.inflation)
      -- SIMD-0392: when rent rises the delegation cannot include the rent reserve.
      let adjusted := if bank.features.active .relax_post_exec_min_balance_check then
          min amount (balance - bank.rentExempt stake.size) else amount
      let stakeData := storeLE (storeLE account.data 156 adjusted 8) 188 payout.credits 8
      let stakeData := if adjusted == 0 && amount != 0 then storeLE stakeData 172 rewarded 8 else stakeData
      next := next.putTracked payout.key { account with lamports := balance, data := stakeData }
    let distributed := rewards.distributedRewards + paid
    if distributed > rewards.totalRewards then throw .partitionedRewards
    next := next.setSysvar sysvarKey (EpochRewardsSysvar.writeDistributed data distributed)
    if fees != 0 then
      let account := next.get sysvarKey
      if account.lamports < fees + bank.rentExempt EpochRewardsSysvar.byteSize then throw .partitionedRewards
      next := next.putTracked sysvarKey { account with lamports := account.lamports - fees }
  if height + 1 ≥ start + count then
    next := next.setSysvar sysvarKey (EpochRewardsSysvar.deactivate (next.get sysvarKey).data)
    if bank.features.active .block_revenue_sharing then
      next := next.putTracked sysvarKey { (next.get sysvarKey) with lamports := max 1 (bank.rentExempt EpochRewardsSysvar.byteSize) }
    next := { next with epochInputs.plan := none }
  return next

end Svm.Epoch
