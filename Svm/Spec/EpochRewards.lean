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

def pda (seed : String) : Option Pubkey := do
  Pubkey.ofBytes? (← (List.range 256).reverse.findSome? fun bump =>
    derivePda Vote.alpenglowFeatureId #[seed.toUTF8] (some (UInt8.ofNat bump)))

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

/-- Preserve the replay model's traversal order for validator snapshots and
reward writes: ascending first address byte, newest update first
among ties. This order is independent of the map used for lookup. -/
def Weights.visitOrder (weights : Weights) : List Pubkey :=
  let firstByte (key : Pubkey) := key.bytes[0]'(by rw [key.size_eq]; decide)
  weights.keys.reverse.mergeSort fun left right => firstByte left ≤ firstByte right

def readWeights (bank : SlotBank) (epoch : Nat) : Option Weights := do
  let account ← bank.account (← weightsAddress)
  let count := loadLE account.data 8 8
  guard (account.owner == Pubkey.systemProgram && loadLE account.data 0 8 == epoch &&
    count ≤ maxValidators && account.data.size == 16 + 40 * count)
  let mut rows := #[]
  for index in [:count] do
    let offset := 16 + 40 * index
    let key ← Pubkey.ofBytes? (account.data.extract offset (offset + 32))
    rows := rows.push (key, loadLE account.data (offset + 32) 8)
  let weights := PubkeyMap.ofArray rows id
  guard (weights.keys.length == count)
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
