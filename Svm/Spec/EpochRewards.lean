import Svm.Spec.Runtime.EpochInflationAccount
import Svm.Spec.EpochInflation
import Svm.Spec.Crypto.SipHash
import Svm.Spec.Runtime.PubkeyMap

namespace Svm.Epoch

def maxValidators : Nat := 2_000
def basisPointsPerUnit : Nat := 10_000
private def maxRewardPartitions : Nat := 43_200

/-- SIMD-0118 describes "seeding" SipHash with the parent blockhash.
`fd_stake_rewards_init` uses zero SipHash keys and feeds the blockhash as
the first 32 message bytes, followed by the stake address at insertion. -/
def partition (parentHash : ByteArray) (stake : Pubkey) (count : Nat) : Nat :=
  if count == 1 then 0
  else (Crypto.SipHash.hash13 0 0 (parentHash ++ stake.bytes) 64).toNat * count / 2 ^ 64

def partitionPlan (payouts : Array Payout) (hash : ByteArray) (count : Nat) : Array (Array Payout) :=
  payouts.foldl (fun partitions payout => partitions.modify (partition hash payout.key count) (·.push payout))
    (Array.replicate count #[])

def pda (seed : String) : Option Pubkey := (Vote.alpenglowPda seed).bind Pubkey.ofBytes?

def weightsAddress := pda "reward_epoch_delegated_stakes"
def inflationAddress := pda "vote_reward_account"

def lookupValidator (validators : Array Validator) (key : Pubkey) := validators.find? (·.vote == key)

def delegations (bank : SlotBank) : Option (Array Delegation) := do
  let order ← bank.epochInputs.stakeOrder
  let mut named : AddressMap Unit := ∅
  let mut result := #[]
  for k in order do
    if !named.contains k then
      named := named.insert k ()
      if let some d := (bank.account k).bind (delegation? k) then result := result.push d
  -- Ordering hints cannot hide or duplicate a live delegation.
  for (k, a) in bank.accounts.entries do
    if !named.contains k then
      if let some d := delegation? k a then result := result.push d
  return result

def rateEpoch (bank : SlotBank) :=
  if bank.features.active .reduce_stake_warmup_cooldown then
    bank.epochSchedule.epochOf (bank.features.activationSlot .reduce_stake_warmup_cooldown)
  else u64Max

abbrev Weights := PubkeyMap Nat

/-- The `reward_epoch_delegated_stakes` PDA layout: the rewarded epoch, then
a `Vec` of `(vote, stake)` pairs. -/
structure DelegatedWeights where
  epoch : Nat
  rows : Array (Pubkey × Nat)

open Bincode.Codec in
def DelegatedWeights.codec : Bincode.Codec DelegatedWeights := record do
  let epoch ← field (·.epoch) u64
  let rows ← field (·.rows) (vec maxValidators (key ⊗ u64))
  return { epoch, rows }

def DelegatedWeights.maxByteSize : Nat := 16 + 40 * maxValidators

def readWeights (bank : SlotBank) (epoch : Nat) : Option Weights := do
  let account ← bank.account (← weightsAddress)
  guard (account.owner == Pubkey.systemProgram)
  let decoded ← DelegatedWeights.codec.decodeExact account.data
  guard (decoded.epoch == epoch)
  let weights := PubkeyMap.ofArray decoded.rows id
  guard (weights.keys.length == decoded.rows.size)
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
    (stakeHistory : Array Entry) (weights : Weights) (current older oldest : PubkeyMap Validator) :
    Option DelegationReward := do
  let stakeStatus := status stake rewarded (rateEpoch bank) stakeHistory
  let inactive := stakeStatus.effective == 0 && stakeStatus.activating == 0
  -- SIMD-0599: exclude inactive delegations before constructing payout partitions.
  if bank.features.active .remove_inactive_stakes && inactive then none
  let needsRentAdjustment := !inactive && stake.amount > stake.balance - bank.rentExempt stake.size
  let weight := weights.getD stake.vote 0
  let validator := current.get? stake.vote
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
      ((oldest.get? stake.vote).orElse fun _ => older.get? stake.vote).getD vote else vote
  let commission := min basisPointsPerUnit source.commission
  -- SIMD-0291 specifies flooring both portions separately. Firedancer
  -- `fd_vote_commission_split_preserve_lamports` and Agave
  -- `commission_split_preserve_lamports` floor the staker's share and
  -- give the remainder to the voter, so the split loses no lamports.
  let stakerShare := inflation * (basisPointsPerUnit - commission) / basisPointsPerUnit
  return ⟨⟨stake.key, observed, stakerShare, fees⟩, inflation - stakerShare⟩

def calculate (bank : SlotBank) (rewarded total : Nat) (stakes : Array Delegation) (stakeHistory : Array Entry)
    (weights : Weights) (current older oldest : Array Validator) : Rewards :=
  let byVote := fun (validator : Validator) => (validator.vote, validator)
  let currentVotes := PubkeyMap.ofArray current byVote
  let olderVotes := PubkeyMap.ofArray older byVote
  let oldestVotes := PubkeyMap.ofArray oldest byVote
  let rows := stakes.filterMap fun stake => do
    let reward ← calculateOne bank rewarded total stake stakeHistory weights currentVotes olderVotes oldestVotes
    return (stake.vote, reward)
  { payouts := rows.map (·.2.payout)
    votes := PubkeyMap.sumBy rows fun (vote, reward) => (vote, reward.voteReward) }

/-- Reuse the boundary plan, or reconstruct it from the saved epoch-credit and
commission snapshots. Live vote accounts can have changed since the boundary. -/
def distributionPlan (bank : SlotBank) (rewards : EpochRewardsSysvar) : Except Gap (Array (Array Payout)) := do
  if let some plan := bank.epochInputs.plan then return plan
  let rewarded := bank.epoch - 1
  let some stakes := delegations bank | throw .partitionedRewards
  let some weights := readWeights bank rewarded | throw .partitionedRewards
  let some stakeHistory := history (bank.get Pubkey.sysvarStakeHistory).data | throw .partitionedRewards
  let snapshots := bank.epochInputs
  let calculated := calculate bank rewarded rewards.totalRewards stakes stakeHistory weights
    snapshots.t1 snapshots.t2 snapshots.t3
  return partitionPlan calculated.payouts rewards.parentBlockhash rewards.partitionCount

private structure PartitionPayments where
  bank : SlotBank
  /-- Both totals include payouts whose stake account is no longer delegated. -/
  inflation : Nat
  fees : Nat

private def payPartition (bank : SlotBank) (payouts : Array Payout) : Except Gap PartitionPayments := do
  let rewarded := bank.epoch - 1
  let mut next := bank
  let mut inflation := 0
  let mut fees := 0
  for payout in payouts do
    inflation := inflation + payout.inflation
    fees := fees + payout.blockFees
    let account := next.get payout.key
    let some stake := delegation? payout.key account | continue
    let balance := account.lamports + payout.inflation + payout.blockFees
    if balance > u64Max then throw .partitionedRewards
    let amount := min u64Max (stake.amount + payout.inflation)
    -- SIMD-0392: when rent rises the delegation cannot include the rent reserve.
    let adjusted := if bank.features.active .relax_post_exec_min_balance_check then
        min amount (balance - bank.rentExempt stake.size) else amount
    let stakeData := StakeDelegation.writeReward account.data adjusted payout.credits
      (if adjusted == 0 && amount != 0 then some rewarded else none)
    next := next.putTracked payout.key { account with lamports := balance, data := stakeData }
  return { bank := next, inflation, fees }

private def recordPartition (payments : PartitionPayments) (rewards : EpochRewardsSysvar) (data : ByteArray) :
    Except Gap SlotBank := do
  let distributed := rewards.distributedRewards + payments.inflation
  if distributed > rewards.totalRewards then throw .partitionedRewards
  let key := Pubkey.sysvarEpochRewards
  let bank := payments.bank.setSysvar key (EpochRewardsSysvar.writeDistributed data distributed)
  if payments.fees == 0 then return bank
  let account := bank.get key
  if account.lamports < payments.fees + bank.rentExempt EpochRewardsSysvar.byteSize then throw .partitionedRewards
  return bank.putTracked key { account with lamports := account.lamports - payments.fees }

private def finishDistribution (bank : SlotBank) : SlotBank :=
  let key := Pubkey.sysvarEpochRewards
  let bank := bank.setSysvar key (EpochRewardsSysvar.deactivate (bank.get key).data)
  let bank := if bank.features.active .block_revenue_sharing then
      bank.putTracked key { (bank.get key) with lamports := max 1 (bank.rentExempt EpochRewardsSysvar.byteSize) }
    else bank
  { bank with epochInputs.plan := none }

/-- SIMD-0118 distributes one partition per block height, not per slot. -/
def distribute (bank : SlotBank) : Except Gap SlotBank := do
  let data := (bank.get Pubkey.sysvarEpochRewards).data
  let some rewards := EpochRewardsSysvar.decode data | return bank
  if !rewards.active then return bank
  let some height := bank.epochInputs.height | throw .partitionedRewards
  let start := rewards.distributionStartHeight
  let count := rewards.partitionCount
  let stop := start + count
  if count == 0 || count > maxRewardPartitions || stop > u64Max then return bank
  if height ≥ stop then return finishDistribution bank

  let plan ← distributionPlan bank rewards
  let bank := { bank with epochInputs.plan := some plan }
  if height < start then return bank
  let some payouts := plan[height - start]? | throw .partitionedRewards
  let payments ← payPartition bank payouts
  let bank ← recordPartition payments rewards data
  return if height + 1 == stop then finishDistribution bank else bank

end Svm.Epoch
