import Svm.Spec.EpochInflation

namespace Svm.Epoch
open SlotBank (le)

/-- SIMD-0118 describes "seeding" SipHash with the parent blockhash.
`fd_stake_rewards_init` uses zero SipHash keys and feeds the blockhash as
the first 32 message bytes, followed by the stake address at insertion. -/
def partition (hash : ByteArray) (key : Pubkey) (count : Nat) : Nat := Id.run do
  if count == 1 then return 0
  let rot (x n : UInt64) := (x <<< n) ||| (x >>> (64-n))
  let round := fun (a b c d : UInt64) =>
    let a := a+b
    let b := rot b 13 ^^^ a
    let a := rot a 32
    let c := c+d
    let d := rot d 16 ^^^ c
    let a := a+d
    let d := rot d 21 ^^^ a
    let c := c+b
    (a, rot b 17 ^^^ c, rot c 32, d)
  let mut s : UInt64 × UInt64 × UInt64 × UInt64 :=
    (0x736f6d6570736575,0x646f72616e646f6d,0x6c7967656e657261,0x7465646279746573)
  for m in ((Array.range 8).map fun i => UInt64.ofNat (loadLE (hash ++ key.bytes) (8*i) 8)).push 0x4000000000000000 do
    let (a,b,c,d) := s
    let (a,b,c,d) := round a b c (d ^^^ m)
    s := (a ^^^ m,b,c,d)
  let (a,b,c,d) := s
  s := (a,b,c ^^^ 255,d)
  for _ in [:3] do
    let (a,b,c,d) := s
    s := round a b c d
  let (a,b,c,d) := s
  return ((a ^^^ b ^^^ c ^^^ d).toNat*count) / 2^64

def partitionPlan (rows : Array Payout) (hash : ByteArray) (count : Nat) : Array (Array Payout) :=
  rows.foldl (fun ps row => ps.modify (partition hash row.key count) (·.push row))
    (Array.replicate count #[])

def pda (seed : String) : Option Pubkey := do
  Pubkey.ofBytes? (← (List.range 256).reverse.findSome? fun bump =>
    derivePda Vote.alpenglowFeatureId #[seed.toUTF8] (some (UInt8.ofNat bump)))

def weightsAddress := pda "reward_epoch_delegated_stakes"
def inflationAddress := pda "vote_reward_account"

def lookupValidator (vs : Array Validator) (k : Pubkey) := vs.find? (·.vote == k)

def delegations (b : SlotBank) : Option (Array Delegation) := do
  return (← b.epochInputs.stakeKeys).filterMap fun k => (b.account k).bind (delegation? k)

def rateEpoch (b : SlotBank) := if b.features.active .reduce_stake_warmup_cooldown then
  EpochSchedule.epochOf b.epochSchedule (b.features.activationSlot .reduce_stake_warmup_cooldown) else u64Max

/-- Epoch accumulators, bucketed on the first byte. Lookups always compare
the complete vote address. Iteration order is not used for ranking. -/
structure Weights where
  buckets : Array (List (ByteArray × Nat)) := Array.replicate 256 []

namespace Weights
def get? (w : Weights) (k : ByteArray) : Option Nat :=
  ((w.buckets[(k.get! 0).toNat]!).find? (·.1 == k)).map Prod.snd
def contains (w : Weights) (k : ByteArray) := (w.get? k).isSome
def getD (w : Weights) (k : ByteArray) (d : Nat) := (w.get? k).getD d
def insert (w : Weights) (k : ByteArray) (n : Nat) : Weights :=
  let i := (k.get! 0).toNat
  ⟨w.buckets.modify i fun xs => (k,n) :: xs.filter (·.1 != k)⟩
def entries (w : Weights) := w.buckets.toList.flatten
end Weights

/-- Index this snapshot by vote address; a later duplicate replaces an earlier one. -/
def indexedVotes (vs : Array Validator) : Pubkey → Option Validator :=
  let indices := vs.zipIdx.foldl (fun (w : Weights) (v,i) => w.insert v.vote.bytes i) {}
  fun k => (indices.get? k.bytes).bind fun i => vs[i]?

def readWeights (b : SlotBank) (epoch : Nat) : Option Weights := do
  let a ← b.account (← weightsAddress)
  let n := loadLE a.data 8 8
  guard (a.owner == Pubkey.systemProgram && loadLE a.data 0 8 == epoch && n ≤ 2000 && a.data.size == 16+40*n)
  let mut w : Weights := {}
  for i in [:n] do
    let off := 16+40*i
    let k := a.data.extract off (off+32)
    guard (!w.contains k)
    w := w.insert k (loadLE a.data (off+32) 8)
  return w

structure Rewards where
  payouts : Array Payout := #[]
  votes : Weights := {}

def calculate (b : SlotBank) (rewarded total : Nat) (ds : Array Delegation) (es : Array Entry)
    (w : Weights) (vs older oldest : Array Validator) : Rewards := Id.run do
  let mut r : Rewards := {}
  let currentVote := indexedVotes vs
  let olderVote := indexedVotes older
  let oldestVote := indexedVotes oldest
  for s in ds do
    let st := status s rewarded (rateEpoch b) es
    let inactive := st.effective == 0 && st.activating == 0
    -- SIMD-0599: exclude inactive delegations before constructing payout partitions.
    if b.features.active .remove_inactive_stakes && inactive then continue
    let adjust := !inactive && s.amount > s.balance-b.rentExempt s.size
    let weight := w.getD s.vote.bytes 0
    let v := currentVote s.vote
    let pending := (v.map (·.pending)).getD 0
    -- SIMD-0123 distributes the validator's pending block revenue by effective stake.
    let fees := if b.features.active .block_revenue_sharing then min pending (pending*st.effective/weight) else 0
    let mut obs := s.observed
    let mut points := 0
    let mut force := false
    let mut voteReward := 0
    if let some v := v then
      let ec := v.credits.back?
      let last := (ec.map (·.credits)).getD 0
      if last < obs then
        obs := last
        force := true
      else if let some e := ec then
        if e.epoch == rewarded && last > obs then
          let earned := last-max obs e.prevCredits
          obs := last
          points := earned*st.effective/weight
          force := earned != 0 && st.effective != 0 && weight == 0
      if total == 0 || s.activation == rewarded then force := true
      if force then points := 0
      if points == 0 && !force && (inactive || obs == s.observed) then obs := s.observed
      -- SIMD-0249: use the oldest applicable snapshot, falling forward if the vote is absent.
      let commission := min 10000 (if b.features.active .delay_commission_updates then
        (((oldestVote s.vote).orElse fun _ => olderVote s.vote).getD v).commission
        else v.commission)
      -- SIMD-0291 specifies flooring both portions separately. Firedancer
      -- `fd_vote_commission_split_preserve_lamports` and Agave
      -- `commission_split_preserve_lamports` floor the staker's share and
      -- give the remainder to the voter, so the split loses no lamports.
      let mine := points*(10000-commission)/10000
      voteReward := points-mine
      points := mine
    if !force && obs == s.observed && points == 0 && voteReward == 0 && fees == 0 && !adjust then continue
    r := {payouts := r.payouts.push ⟨s.key,obs,points,fees⟩
          votes := r.votes.insert s.vote.bytes (r.votes.getD s.vote.bytes 0 + voteReward)}
  return r

/-- SIMD-0118 distributes one partition per block height, not per slot.
Resuming an active sysvar needs the epoch-credit and commission snapshots;
never derive them from a vote account after the boundary. -/
def distribute (b : SlotBank) : Except Gap SlotBank := do
  let k := Pubkey.sysvarEpochRewards
  let data := (b.get k).data
  let some rewards := EpochRewardsSysvar.decode data | return b
  if !rewards.active then return b
  let some height := b.epochInputs.height | throw .partitionedRewards
  let start := rewards.distributionStartHeight
  let count := rewards.partitionCount
  if count == 0 || count > 43200 || start+count > u64Max then return b
  let mut next := b
  if height < start+count then
    let ps ← match b.epochInputs.plan with
      | some p => pure p
      | none => do
        let some ds := delegations b | throw .partitionedRewards
        let some w := readWeights b (b.epoch-1) | throw .partitionedRewards
        let some es := history (b.get Pubkey.sysvarStakeHistory).data | throw .partitionedRewards
        let r := calculate b (b.epoch-1) rewards.totalRewards ds es w b.epochInputs.t1 b.epochInputs.t2 b.epochInputs.t3
        pure (partitionPlan r.payouts rewards.parentBlockhash count)
    next := {next with epochInputs.plan := some ps}
    if height < start then return next
    let some rows := ps[height-start]? | throw .partitionedRewards
    let mut paid := 0
    let mut fees := 0
    for row in rows do
      paid := paid+row.inflation
      fees := fees+row.blockFees
      let a := next.get row.key
      let some s := delegation? row.key a | continue
      let balance := a.lamports+row.inflation+row.blockFees
      if balance > u64Max then throw .partitionedRewards
      let amount := min u64Max (s.amount+row.inflation)
      -- SIMD-0392: when rent rises the delegation cannot include the rent reserve.
      let adj := if b.features.active .relax_post_exec_min_balance_check then min amount (balance-b.rentExempt s.size) else amount
      let d := storeLE (storeLE a.data 156 adj 8) 188 row.credits 8
      let d := if adj == 0 && amount != 0 then storeLE d 172 (b.epoch-1) 8 else d
      next := next.putTracked row.key {a with lamports := balance, data := d}
    let distributed := rewards.distributedRewards + paid
    if distributed > rewards.totalRewards then throw .partitionedRewards
    next := next.setSysvar k (EpochRewardsSysvar.writeDistributed data distributed)
    if fees != 0 then
      if (next.get k).lamports < fees+b.rentExempt EpochRewardsSysvar.byteSize then throw .partitionedRewards
      next := next.putTracked k {(next.get k) with lamports := (next.get k).lamports-fees}
  if height+1 ≥ start+count then
    next := next.setSysvar k (EpochRewardsSysvar.deactivate (next.get k).data)
    if b.features.active .block_revenue_sharing then
      next := next.putTracked k {(next.get k) with lamports := max 1 (b.rentExempt EpochRewardsSysvar.byteSize)}
    next := {next with epochInputs.plan := none}
  return next

end Svm.Epoch
