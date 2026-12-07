import Svm.Spec.FeatureAccounts
import Svm.Spec.EpochRewards
import Svm.Spec.EpochMigration
import Svm.Spec.Crypto.Bls12381Enc

/-! `fd_runtime_process_new_epoch`: feature accounts, stake history, vote
snapshot rotation, inflation and fee rewards, followed by partition payouts. -/
namespace Svm.Epoch

/-! Bincode `Feature { activated_at: Option<u64> }`, stored in a 9-byte account. -/
namespace FeatureAccount
private def byteSize : Nat := 9
private def codec : Bincode.Codec (Option Nat) := Bincode.Codec.option Bincode.Codec.u64

private def decode (a : Account) : Option (Option Nat) := do
  guard (a.owner == Pubkey.featureProgram && a.lamports != 0 && a.data.size ≥ byteSize)
  codec.decode a.data

private def activate (data : ByteArray) (slot : Nat) : ByteArray :=
  (codec.enc (some slot)).copySlice 0 data 0 byteSize
end FeatureAccount

private def restoreFeatureAccounts (bank : SlotBank) (activate : Bool) : Except Gap SlotBank := do
  if !bank.epochInputs.featuresComplete then throw .epochActivation
  let mut next := bank
  let mut slots : Array Nat := #[]
  for feature in Feature.all do
    let key := feature.address
    let account := next.get key
    let decoded := if feature.reverted then none else FeatureAccount.decode account
    if activate && decoded == some none then
      next := next.putTracked key { account with data := FeatureAccount.activate account.data next.slot }
    let slot := if feature.cleanedUp then 0
      else match decoded with
        | none => u64Max
        | some none => if activate then next.slot else next.slot + 1
        | some (some s) => s
    slots := slots.push slot
  let activationSlot := fun (feature : Feature) => slots.getD feature.ctorIdx u64Max
  return { next with features := ⟨fun feature => activationSlot feature ≤ bank.slot, activationSlot⟩ }

/-- SIMD-0437's five absolute rent rates, then SIMD-0438's independent reset.
If gates activate together they are applied in this order. -/
private def rentRateGates : Array (Feature × Nat) :=
  #[(.set_lamports_per_byte_to_6333, 6333), (.set_lamports_per_byte_to_5080, 5080),
    (.set_lamports_per_byte_to_2575, 2575), (.set_lamports_per_byte_to_1322, 1322),
    (.set_lamports_per_byte_to_696, 696), (.set_lamports_per_byte_to_6960, 6960)]

private def activatedHere (bank : SlotBank) (feature : Feature) : Bool :=
  bank.features.activationSlot feature == bank.slot

private def updateRent (bank : SlotBank) : SlotBank := Id.run do
  let mut next := bank
  -- SIMD-0194: fold the old exemption threshold into the rate and publish 1.0.
  if activatedHere bank .deprecate_rent_exemption_threshold then
    let oldRate := (UInt64.ofNat (bank.rent.lamportsPerByteYear)).toFloat
    let threshold := Float.ofBits (UInt64.ofNat (bank.rent.exemptionThresholdBits))
    let rate := (oldRate * threshold).toUInt64
    let rent : RentSysvar := ⟨rate.toNat, (1.0 : Float).toBits.toNat, 50⟩
    next := ({ next with rent }).setSysvar Pubkey.sysvarRent rent.encode
  for (gate, rate) in rentRateGates do
    if activatedHere bank gate then
      let rent := {next.rent with lamportsPerByteYear := rate}
      next := ({ next with rent }).setSysvar Pubkey.sysvarRent rent.encode
  return next

private def updateInflationParameters (bank : SlotBank) : SlotBank :=
  let inflation := bank.epochInputs.inflation.map fun params =>
    let params := if activatedHere bank .remove_runtime_float_ops then { params with initial := 0.08 } else params
    if activatedHere bank .double_disinflation_rate then { params with taper := 0.30 } else params
  { bank with epochInputs.inflation := inflation }

private def createBuiltinAccounts (bank : SlotBank) : SlotBank := Id.run do
  let mut next := bank
  let builtins := #[(Feature.enable_loader_v4, Pubkey.loaderV4, "loader_v4"),
                    (.zk_token_sdk_enabled, Pubkey.zkTokenProofProgram, "zk_token_proof_program"),
                    (.zk_elgamal_proof_program_enabled, Pubkey.zkElGamalProofProgram, "zk_elgamal_proof_program")]
  for (gate, key, name) in builtins do
    if activatedHere bank gate then
      next := next.putTracked key {
        owner := Pubkey.nativeLoader, executable := true, lamports := max 1 (next.get key).lamports, data := name.toUTF8 }
  return next

private def featureProgramDigest := 0x31f88b89d328b48bfcd98cf2fc18fe2e9806d8132caae9d500c4f2ec334f5331
private def slashingProgramDigest := 0x9260b9ac8dfa1a6ed1022380a713bec7b75979ae136e91f9a86795b51c6c489f
private def pataDigest := 0x4e008052b0a7ac695482474946700abe70e9cfd03d178aa8887b02674e7f7d9e

private def migrateCorePrograms (bank : SlotBank) : SlotBank := Id.run do
  let mut next := bank
  -- SIMD-0089: the feature program itself is installed via the SIMD-0088
  -- Core BPF migration; restoring activation slots is a separate bank operation.
  if bank.features.active .migrate_feature_gate_program_to_core_bpf then
    next := migrate next Pubkey.featureProgram Pubkey.featureBuffer featureProgramDigest false
  if bank.features.active .enshrine_slashing_program then
    next := migrate next Pubkey.slashingProgram Pubkey.slashingBuffer slashingProgramDigest false
  -- SIMD-0567 replaces the associated token program, not the SIMD-0266 Token program.
  if activatedHere bank .replace_ata_with_p_ata then
    next := migrate next Pubkey.associatedTokenProgram Pubkey.pataBuffer pataDigest true
  return next

def restoreFeatures (bank : SlotBank) (activate : Bool) : Except Gap SlotBank := do
  let bank ← restoreFeatureAccounts bank activate
  if !activate then return bank
  let bank := updateRent bank
  let bank := updateInflationParameters bank
  return migrateCorePrograms (createBuiltinAccounts bank)

/-- Compute the rewarded epoch's entry against the *old* history. The account
write is later: subsequent stake calculations use the returned history. -/
private def updateStakeHistory (bank : SlotBank) (rewarded : Nat) (stakes : Array Delegation) :
    Except Gap (Array Entry) := do
  let account := bank.get Pubkey.sysvarStakeHistory
  let some previous := (if account.lamports == 0 then some #[] else history account.data) | throw .newEpoch
  let rateChange := rateEpoch bank
  let mut sum : Status := {}
  for stake in stakes do
    let contribution := status stake rewarded rateChange previous
    sum := { effective := (sum.effective + contribution.effective) % 2 ^ 64
             activating := (sum.activating + contribution.activating) % 2 ^ 64
             deactivating := (sum.deactivating + contribution.deactivating) % 2 ^ 64 }
  return insertHistory previous ⟨sum, rewarded⟩

def effectiveWeights (bank : SlotBank) (epoch : Nat) (stakes : Array Delegation)
    (stakeHistory : Array Entry) : Weights :=
  let rateChange := rateEpoch bank
  PubkeyMap.sumBy stakes fun stake => (stake.vote, (status stake epoch rateChange stakeHistory).effective)

/-- SIMD-0357: require a BLS key and enough balance for rent plus the ticket;
at the 2,000-validator cutoff, omit everyone tied with the 2,001st account.
Return the selected validators in vote-address order. -/
private def readVotes (bank : SlotBank) (amounts : Weights) (ticket : Nat) : Except Gap (Array Validator) := do
  let mut validators := #[]
  for key in amounts.keys do
    let stake := amounts.getD key 0
    let account := bank.get key
    if stake == 0 || account.owner != Pubkey.voteProgram then continue
    if account.data.size == Vote.stateV5Size then throw .voteV5
    if account.data.size != Vote.stateV4Size then continue
    let some (.current vote) := Vote.decode key account.data | continue
    let some bls := vote.blsPubkey | continue
    let reserved := if bank.features.active .block_revenue_sharing then vote.pendingDelegatorRewards else 0
    if account.lamports - reserved < bank.rentExempt account.data.size + ticket ||
        bank.features.active .enforce_validator_location_registration then continue
    let validBls := bls.size == 48 && bls.get! 0 &&& 0x40 == 0 && (Crypto.Bls12381.g1Decompress bls true).isSome
    let commission := if bank.features.active .commission_rate_in_basis_points then vote.inflationRewardsCommissionBps
      else vote.inflationRewardsCommissionBps / 100 * 100
    validators := validators.push {
      vote := key, node := vote.nodePubkey, stake, blockRevenueCollector := vote.blockRevenueCollector
      blockRevenueCommissionBps := vote.blockRevenueCommissionBps, blsPubkey := if validBls then some bls else none
      commission, collector := vote.inflationRewardsCollector, pending := vote.pendingDelegatorRewards
      credits := vote.epochCredits.filter fun entry =>
        !(entry.epoch == u64Max && entry.credits == u64Max && entry.prevCredits == u64Max) }
  -- Beyond `maxValidators`, only those staked above the first one left out stay.
  let byStake := validators.toList.mergeSort fun left right => left.stake ≥ right.stake
  if let some cut := byStake[maxValidators]? then
    validators := validators.filter (·.stake > cut.stake)
  return (validators.toList.mergeSort fun left right => !(right.vote < left.vote)).toArray

/-- Encode the vote-address-ordered snapshot from `readVotes`. -/
private def writeDelegatedWeights (bank : SlotBank) (rewarded : Nat) (validators : Array Validator)
    (weights : Weights) : Except Gap SlotBank := do
  let rows := validators.map fun v => (v.vote, weights.getD v.vote 0)
  let data := DelegatedWeights.codec.enc ⟨rewarded, rows⟩
  let some key := weightsAddress | throw .newEpoch
  return bank.putTracked key
    { emptyAccount with lamports := max 1 (bank.rentExempt DelegatedWeights.maxByteSize), data }

private def chargeValidatorAdmission (bank : SlotBank) (validators : Array Validator) (ticket : Nat) : SlotBank := Id.run do
  let mut next := bank
  for validator in validators do
    let account := next.get validator.vote
    next := next.putTracked validator.vote { account with lamports := account.lamports - ticket }
  -- SIMD-0357 sends the deducted tickets to the incinerator.
  if validators.isEmpty then return next
  let incinerator := next.get Pubkey.incinerator
  return next.putTracked Pubkey.incinerator { incinerator with lamports := incinerator.lamports + validators.size * ticket }

private structure InflationRecord where
  key : Pubkey
  current : InflationBudget
  totalRewards : Nat

private def readInflationAccount (bank : SlotBank) (rewarded : Nat) : Except Gap InflationRecord := do
  let some key := inflationAddress | throw .newEpoch
  let account := bank.get key
  if account.owner != Pubkey.systemProgram then throw .newEpoch
  let some state := EpochInflationAccount.decode account.data | throw .newEpoch
  let some entry := state.forEpoch rewarded | throw .newEpoch
  return ⟨key, state.current, entry.maxReward⟩

private def sweepPendingDelegatorRewards (bank : SlotBank) (current older : Array Validator) (weights : Weights) :
    SlotBank × Nat := Id.run do
  if !bank.features.active .block_revenue_sharing then return (bank, 0)
  let mut next := bank
  let mut swept := 0
  for validator in older do
    let account := next.get validator.vote
    if account.owner != Pubkey.voteProgram then continue
    let some off := Vote.v4PendingRewardsOffset account.data | continue
    let pending := loadLE account.data off 8
    if pending == 0 then continue
    let noWeight := (lookupValidator current validator.vote).isSome && weights.getD validator.vote 0 == 0
    let charge := if noWeight then 0 else pending
    swept := swept + charge
    next := next.putTracked validator.vote { account with lamports := account.lamports - charge, data := storeLE account.data off 0 8 }
  return (next, swept)

structure VotePayments where
  bank : SlotBank
  /-- Allocated rewards, including skipped credits: the initial distributed sysvar amount. -/
  distributed : Nat
  /-- Successful non-incinerator credits, counted towards the next inflation budget. -/
  credited : Nat

def payVotes (bank : SlotBank) (validators : Array Validator) (votes : Weights) : VotePayments := Id.run do
  let mut next := bank
  let mut credited := 0
  let mut distributed := 0
  -- SIMD-0232 routes inflation commissions to collectors independently of block fees.
  let custom := bank.features.active .custom_commission_collector
  let allocations := validators.filterMap fun vote => do
    let amount := votes.getD vote.vote 0
    guard (amount != 0)
    return (if custom then vote.collector else vote.vote, amount)
  let collectors : Weights := PubkeyMap.sumBy allocations id
  for key in collectors.keys do
    let total := collectors.getD key 0
    distributed := distributed + total
    let self := !custom || ((lookupValidator validators key).any fun vote => vote.collector == key && votes.getD key 0 != 0)
    let reward := if self then votes.getD key 0 else total
    let account := next.get key
    let balance := account.lamports + reward
    if balance > u64Max then continue
    if !self && (account.owner != Pubkey.systemProgram || reservedKeys.contains key ||
        (key != Pubkey.incinerator && balance < next.rentExempt account.data.size &&
        !(next.features.active .relax_post_exec_min_balance_check && account.lamports != 0))) then continue
    next := next.putTracked key { account with lamports := balance }
    if key != Pubkey.incinerator then credited := credited + reward
  return { bank := next, distributed, credited }

private def initEpochRewardsSysvar (payments : VotePayments) (height total swept : Nat) (payouts : Array Payout) :
    Except Gap (SlotBank × Array (Array Payout)) := do
  let bank := payments.bank
  let schedule := bank.epochSchedule
  let storesPerBlock := bank.slotParams.maxBlockUnits * 4096 / 60_000_000
  let count := if schedule.warmup && bank.epoch < schedule.firstNormalEpoch then 1
    else max 1 (min ((payouts.size + storesPerBlock - 1) / storesPerBlock) (schedule.slotsPerEpoch / 10))
  let some (parentHash, _) := bank.blockhashQueue.back? | throw .newEpoch
  -- SIMD-0118 describes total_points as a restart input. In the pinned
  -- Alpenglow path `fd_rewards.c` uses stored weights and initializes total_points to zero.
  let sysvar : EpochRewardsSysvar :=
    { distributionStartHeight := height + 1, partitionCount := count, parentBlockhash := parentHash
      totalPoints := 0, totalRewards := total, distributedRewards := payments.distributed, active := true }
  let mut next := bank.setSysvar Pubkey.sysvarEpochRewards sysvar.encode
  if swept != 0 then
    let account := next.get Pubkey.sysvarEpochRewards
    next := next.putTracked Pubkey.sysvarEpochRewards { account with lamports := account.lamports + swept }
  return (next, partitionPlan payouts parentHash count)

private def updateInflationAccount (bank : SlotBank) (previous : InflationRecord) (capitalization : Nat) :
    Except Gap SlotBank := do
  let some maxReward := budget bank capitalization | throw .newEpoch
  let data := EpochInflationAccount.encode ⟨⟨maxReward, bank.epochSchedule.slotsPerEpoch, bank.epoch⟩, some previous.current⟩
  return bank.putTracked previous.key { emptyAccount with lamports := max 1 (bank.rentExempt data.size), data }

def rotateSnapshots (bank : SlotBank) (rewarded : Nat) (previousLeaders : Array VoteStake)
    (current older oldest : Array Validator) (plan : Array (Array Payout)) : SlotBank :=
  let stakes := PubkeyMap.ofArray current fun validator => (validator.vote, validator.stake)
  let totalStake := current.foldl (fun total validator => total + validator.stake) 0
  let previous := ((rewarded, previousLeaders) :: bank.epochInputs.previousLeaders).filter
    (fun (epoch, _) => epoch + 3 ≥ bank.epoch)
  let inputs := { bank.epochInputs with t1 := current, t2 := older, t3 := oldest
                                        plan := some plan, previousLeaders := previous }
  { bank with leaderStakes := older.map (·.toVoteStake)
              epochStakes := .known totalStake (some fun key => stakes.getD key 0)
              epochInputs := inputs }

def rollover (parent : SlotBank) : Except Gap SlotBank := do
  let some height := parent.epochInputs.height | throw .newEpoch
  let some stakes := delegations parent | throw .newEpoch
  let bank ← restoreFeatures parent true
  let rewarded := bank.parentEpoch
  let stakeHistory ← updateStakeHistory bank rewarded stakes
  let currentWeights := effectiveWeights bank bank.epoch stakes stakeHistory
  let rewardedWeights := effectiveWeights bank rewarded stakes stakeHistory

  -- SIMD-0525 scales the SIMD-0357 admission ticket with the effective slot duration.
  let ticket := bank.slotParams.maxBlockUnits * 80 / 3
  let validators ← readVotes bank currentWeights ticket
  let bank ← writeDelegatedWeights bank rewarded validators rewardedWeights
  let bank := chargeValidatorAdmission bank validators ticket

  let inflation ← readInflationAccount bank rewarded
  let older := bank.epochInputs.t1
  let oldest := if bank.epoch == rewarded + 1 then bank.epochInputs.t2 else #[]
  let rewards := calculate bank rewarded inflation.totalRewards stakes stakeHistory rewardedWeights validators older oldest
  let (bank, swept) := sweepPendingDelegatorRewards bank validators oldest rewardedWeights
  let payments := payVotes bank validators rewards.votes
  let (bank, plan) ← initEpochRewardsSysvar payments height inflation.totalRewards swept rewards.payouts

  let stakeInflation := rewards.payouts.foldl (fun total payout => total + payout.inflation) 0
  let bank ← updateInflationAccount bank inflation (parent.capitalization + payments.credited + stakeInflation)
  let bank := bank.setSysvar Pubkey.sysvarStakeHistory (encodeHistory stakeHistory)
  return rotateSnapshots bank rewarded parent.leaderStakes validators older oldest plan

def prepare (bank : SlotBank) : Except Gap SlotBank := do
  if bank.slot == 0 then throw .genesis
  let bank := if bank.slot == 1 && bank.epoch == 0 then { bank with epochInputs.height := some 1 } else bank
  -- Firedancer treats slot index zero as a boundary even if the supplied
  -- parent has the same epoch. The epoch-change test also catches a skipped first slot.
  let boundary := bank.epoch != bank.parentEpoch || bank.slot == bank.epochSchedule.firstSlotOf bank.epoch
  let bank ← if boundary then rollover bank else pure bank
  let bank ← distribute bank
  -- On the last slot LoaderV3.deployProgram checks next-slot visibility:
  -- expose pending activationSlot = slot + 1 without activating the accounts yet.
  if bank.epochSchedule.epochOf (bank.slot + 1) != bank.epoch then restoreFeatures bank false else pure bank

end Svm.Epoch
