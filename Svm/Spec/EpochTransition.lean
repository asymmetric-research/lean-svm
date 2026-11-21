import Svm.Spec.FeatureAccounts
import Svm.Spec.EpochRewards
import Svm.Spec.EpochMigration
import Svm.Spec.Crypto.Bls12381Enc

/-! `fd_runtime_process_new_epoch`: feature accounts, stake history, vote
snapshot rotation, inflation and fee rewards, followed by partition payouts. -/
namespace Svm.Epoch
open SlotBank (le)

def restoreFeatures (bank : SlotBank) (activate : Bool) : Except Gap SlotBank := do
  if !bank.epochInputs.featuresComplete then throw .epochActivation
  let mut b := bank
  let mut slots : Array Nat := #[]
  for f in Feature.all do
    let k := f.address
    let a := b.get k
    let valid := !f.reverted && a.owner == Pubkey.featureProgram && a.lamports != 0 &&
      a.data.size ≥ 9 && a.data.get! 0 ≤ 1
    let pending := valid && a.data.get! 0 == 0
    if activate && pending then
      b := b.putTracked k {a with data := storeLE (a.data.set! 0 1) 1 b.slot 8}
    let slot := if f.cleanedUp then 0 else if !valid then u64Max else if pending then
      (if activate then b.slot else b.slot+1) else loadLE a.data 1 8
    slots := slots.push slot
  let atSlot := fun (g : Feature) => slots.getD g.ctorIdx u64Max
  let f : FeatureSet := ⟨fun g => atSlot g ≤ bank.slot, atSlot⟩
  b := {b with features := f}
  if !activate then return b
  let just := fun g => atSlot g == bank.slot
  -- SIMD-0194: fold the old exemption threshold into the rate and publish 1.0.
  if just .deprecate_rent_exemption_threshold then
    let rate := ((UInt64.ofNat (loadLE b.rent 0 8)).toFloat * Float.ofBits (UInt64.ofNat (loadLE b.rent 8 8))).toUInt64
    let rent := ((le 8 rate.toNat ++ le 8 (1.0 : Float).toBits.toNat).push 50)
    b := ({b with rent}).setSysvar Pubkey.sysvarRent rent
  -- SIMD-0437: each of the five reductions sets an absolute rate.
  -- The separate SIMD-0438 safeguard restores 6960; it is not a sixth reduction.
  for (gate,n) in #[(Feature.set_lamports_per_byte_to_6333,6333),(.set_lamports_per_byte_to_5080,5080),
      (.set_lamports_per_byte_to_2575,2575),(.set_lamports_per_byte_to_1322,1322),
      (.set_lamports_per_byte_to_696,696),(.set_lamports_per_byte_to_6960,6960)] do
    if just gate then
      let rent := storeLE (b.rent.extract 0 17) 0 n 8
      b := ({b with rent}).setSysvar Pubkey.sysvarRent rent
  if just .remove_runtime_float_ops then
    b := {b with epochInputs.inflation := b.epochInputs.inflation.map (·.set! 0 0.08)}
  if just .double_disinflation_rate then
    b := {b with epochInputs.inflation := b.epochInputs.inflation.map (·.set! 2 0.30)}
  for (gate,k,name) in #[(Feature.enable_loader_v4,Pubkey.loaderV4,"loader_v4"),
      (.zk_token_sdk_enabled,Pubkey.zkTokenProofProgram,"zk_token_proof_program"),
      (.zk_elgamal_proof_program_enabled,Pubkey.zkElGamalProofProgram,"zk_elgamal_proof_program")] do
    if just gate then
      b := b.putTracked k {owner := Pubkey.nativeLoader, executable := true, lamports := max 1 (b.get k).lamports, data := name.toUTF8}
  -- SIMD-0089: the feature program itself is installed via the SIMD-0088
  -- Core BPF migration; restoring feature activation slots above is a bank operation.
  if f.active .migrate_feature_gate_program_to_core_bpf then
    b := migrate b Pubkey.featureProgram Pubkey.featureBuffer 0x31f88b89d328b48bfcd98cf2fc18fe2e9806d8132caae9d500c4f2ec334f5331 false
  if f.active .enshrine_slashing_program then
    b := migrate b Pubkey.slashingProgram Pubkey.slashingBuffer 0x9260b9ac8dfa1a6ed1022380a713bec7b75979ae136e91f9a86795b51c6c489f false
  -- SIMD-0567 replaces the associated token program, not the SIMD-0266 Token program.
  if just .replace_ata_with_p_ata then
    b := migrate b Pubkey.associatedTokenProgram Pubkey.pataBuffer 0x4e008052b0a7ac695482474946700abe70e9cfd03d178aa8887b02674e7f7d9e true
  return b

/-- SIMD-0357: require a BLS key and enough balance for rent plus the ticket;
at the 2,000-validator cutoff, omit everyone tied with the 2,001st account. -/
private def readVotes (b : SlotBank) (amounts : Weights) (vat : Nat) : Except Gap (Array Validator) := do
  let mut vs := #[]
  for (bytes,n) in amounts.entries do
    let some k := Pubkey.ofBytes? bytes | continue
    let a := b.get k
    if n == 0 || a.owner != Pubkey.voteProgram then continue
    if a.data.size == Vote.stateV5Size then throw .voteV5
    if a.data.size != Vote.stateV4Size then continue
    let some (.current s) := Vote.decode k a.data | continue
    let some bls := s.blsPubkey | continue
    let balance := a.lamports - (if b.features.active .block_revenue_sharing then s.pendingDelegatorRewards else 0)
    if balance < b.rentExempt a.data.size + vat || b.features.active .enforce_validator_location_registration then continue
    let valid := bls.size == 48 && bls.get! 0 &&& 0x40 == 0 && (Crypto.Bls12381.g1Decompress bls true).isSome
    vs := vs.push ({ vote := k, node := s.nodePubkey, stake := n, blockRevenueCollector := s.blockRevenueCollector
                     blockRevenueCommissionBps := s.blockRevenueCommissionBps, blsPubkey := if valid then some bls else none
                     commission := if b.features.active .commission_rate_in_basis_points then s.inflationRewardsCommissionBps
                                   else s.inflationRewardsCommissionBps/100*100
                     collector := s.inflationRewardsCollector
                     pending := s.pendingDelegatorRewards
                     credits := s.epochCredits.filter fun e => !(e.epoch == u64Max && e.credits == u64Max && e.prevCredits == u64Max) } : Validator)
  if vs.size > 2000 then
    let sorted := vs.toList.mergeSort fun a b => a.stake ≥ b.stake
    let cut := (sorted[2000]!).stake
    vs := vs.filter (·.stake > cut)
  return vs

structure VotePayments where
  bank : SlotBank
  /-- Vote rewards allocated for distribution, including skipped credits.
  This is the starting distributed amount in the epoch-rewards sysvar. -/
  distributed : Nat
  /-- Successful credits to non-incinerator collectors. Only these vote
  rewards count towards capitalization for the next inflation budget. -/
  credited : Nat

def payVotes (bank : SlotBank) (vs : Array Validator) (votes : Weights) : VotePayments := Id.run do
  let mut b := bank
  let mut credited := 0
  let mut distributed := 0
  -- SIMD-0232 routes inflation commissions to collectors independently of block fees.
  let custom := b.features.active .custom_commission_collector
  let mut collectors : Weights := {}
  for v in vs do
    let n := votes.getD v.vote.bytes 0
    if n != 0 then
      let k := if custom then v.collector else v.vote
      collectors := collectors.insert k.bytes (collectors.getD k.bytes 0 + n)
      distributed := distributed+n
  for (bytes,total) in collectors.entries do
    let some k := Pubkey.ofBytes? bytes | continue
    let self := !custom || ((lookupValidator vs k).any fun v => v.collector == k && votes.getD bytes 0 != 0)
    let reward := if self then votes.getD bytes 0 else total
    let a := b.get k
    let post := a.lamports+reward
    if post > u64Max then continue
    if !self && (a.owner != Pubkey.systemProgram || reservedKeys.contains k ||
        (k != Pubkey.incinerator && post < b.rentExempt a.data.size &&
        !(b.features.active .relax_post_exec_min_balance_check && a.lamports != 0))) then continue
    b := b.putTracked k {a with lamports := post}
    if k != Pubkey.incinerator then credited := credited+reward
  return { bank := b, distributed, credited }

def rollover (parent : SlotBank) : Except Gap SlotBank := do
  let some height := parent.epochInputs.height | throw .newEpoch
  let some ds := delegations parent | throw .newEpoch
  let mut b ← restoreFeatures parent true
  let rewarded := b.parentEpoch
  let old := b.get Pubkey.sysvarStakeHistory
  let some es := (if old.lamports == 0 then some #[] else history old.data) | throw .newEpoch
  let rate := rateEpoch b
  let mut sum : Status := {}
  for s in ds do
    let st := status s rewarded rate es
    sum := ⟨(sum.effective+st.effective)%2^64,(sum.activating+st.activating)%2^64,(sum.deactivating+st.deactivating)%2^64⟩
  let es := insertHistory es ⟨sum,rewarded⟩
  let mut amounts : Weights := {}
  let mut weights : Weights := {}
  for s in ds do
    let k := s.vote.bytes
    let active := (status s b.epoch rate es).effective
    amounts := amounts.insert k (amounts.getD k 0 + active)
    weights := weights.insert k (weights.getD k 0 + (status s rewarded rate es).effective)
  -- SIMD-0525 scales the SIMD-0357 ticket with the effective slot duration;
  -- 60M units at 400 ms gives the original 1.6 SOL.
  let vat := b.slotParams.maxBlockUnits * 80 / 3
  let vs ← readVotes b amounts vat
  let sorted := vs.toList.mergeSort fun x y => !Leaders.keyLt y.vote x.vote
  let wd := sorted.foldl (fun d v => d ++ v.vote.bytes ++ le 8 (weights.getD v.vote.bytes 0)) (le 8 rewarded ++ le 8 vs.size)
  let some wk := weightsAddress | throw .newEpoch
  b := b.putTracked wk {emptyAccount with lamports := max 1 (b.rentExempt (16+40*2000)), data := wd}
  for v in vs do
    let a := b.get v.vote
    b := b.putTracked v.vote {a with lamports := a.lamports-vat}
  -- SIMD-0357 sends the tickets deducted above to the incinerator.
  if !vs.isEmpty then b := b.putTracked Pubkey.incinerator {(b.get Pubkey.incinerator) with
    lamports := (b.get Pubkey.incinerator).lamports + vs.size*vat}
  let some ik := inflationAddress | throw .newEpoch
  let ia := b.get ik
  let inf := ia.data
  if ia.owner != Pubkey.systemProgram || !((inf.size == 25 && inf.get! 24 == 0) ||
      (inf.size == 49 && inf.get! 24 == 1)) then throw .newEpoch
  let total ← if loadLE inf 16 8 == rewarded then pure (loadLE inf 0 8)
    else if inf.size == 49 && loadLE inf 41 8 == rewarded then pure (loadLE inf 25 8) else throw .newEpoch
  let old1 := b.epochInputs.t1
  let old2 := if b.epoch == rewarded+1 then b.epochInputs.t2 else #[]
  let r := calculate b rewarded total ds es weights vs old1 old2
  let mut swept := 0
  if b.features.active .block_revenue_sharing then
    for v in old2 do
      let a := b.get v.vote
      if a.owner != Pubkey.voteProgram || a.data.size != Vote.stateV4Size || loadLE a.data 0 4 != 3 then continue
      let pending := loadLE a.data 136 8
      if pending == 0 then continue
      let charge := if (lookupValidator vs v.vote).isSome && weights.getD v.vote.bytes 0 == 0 then 0 else pending
      swept := swept+charge
      b := b.putTracked v.vote {a with lamports := a.lamports-charge, data := storeLE a.data 136 0 8}
  let votePayments := payVotes b vs r.votes
  b := votePayments.bank
  let stores := b.slotParams.maxBlockUnits*4096/60000000
  let partitionCount := if b.epochSchedule.get! 16 != 0 && b.epoch < EpochSchedule.firstNormalEpoch b.epochSchedule then 1
    else max 1 (min ((r.payouts.size+stores-1)/stores) (EpochSchedule.slotsPerEpoch b.epochSchedule / 10))
  let some (hash,_) := b.blockhashQueue.back? | throw .newEpoch
  -- SIMD-0118 describes total_points as a restart input. In the pinned
  -- Alpenglow path `fd_rewards.c` initializes it to zero: distribution
  -- uses the epoch's stored weights rather than that points denominator.
  let sysvar : EpochRewardsSysvar :=
    { distributionStartHeight := height+1, partitionCount, parentBlockhash := hash
      totalPoints := 0, totalRewards := total, distributedRewards := votePayments.distributed, active := true }
  b := b.setSysvar Pubkey.sysvarEpochRewards sysvar.encode
  if swept != 0 then
    let a := b.get Pubkey.sysvarEpochRewards
    b := b.putTracked Pubkey.sysvarEpochRewards {a with lamports := a.lamports+swept}
  let cap := parent.capitalization + votePayments.credited + r.payouts.foldl (fun n row => n+row.inflation) 0
  let some maxReward := budget b cap | throw .newEpoch
  let idata := le 8 maxReward ++ le 8 (EpochSchedule.slotsPerEpoch b.epochSchedule) ++ le 8 b.epoch ++ ⟨#[1]⟩ ++ inf.extract 0 24
  b := b.putTracked ik {emptyAccount with lamports := max 1 (b.rentExempt idata.size), data := idata}
  b := b.setSysvar Pubkey.sysvarStakeHistory (encodeHistory es)
  let stakes := vs.foldl (fun (m : Weights) v => m.insert v.vote.bytes v.stake) {}
  let prev := ((rewarded,parent.leaderStakes) :: b.epochInputs.previousLeaders).filter (fun x => x.1+3 ≥ b.epoch)
  let inputs := {b.epochInputs with t1 := vs, t2 := old1, t3 := old2, plan := some (partitionPlan r.payouts hash partitionCount), previousLeaders := prev}
  return {b with leaderStakes := old1.map (·.toVoteStake)
                 epochStakes := .known (vs.foldl (fun n v => n+v.stake) 0) (some fun k => stakes.getD k.bytes 0)
                 epochInputs := inputs}

def prepare (b : SlotBank) : Except Gap SlotBank := do
  if b.slot == 0 then throw .genesis
  let b := if b.slot == 1 && b.epoch == 0 then {b with epochInputs.height := some 1} else b
  let boundary := b.epoch != b.parentEpoch || b.slot == EpochSchedule.firstSlotOf b.epochSchedule b.epoch
  let b ← if boundary then rollover b else pure b
  let b ← distribute b
  if EpochSchedule.epochOf b.epochSchedule (b.slot+1) != b.epoch then restoreFeatures b false else pure b

end Svm.Epoch
