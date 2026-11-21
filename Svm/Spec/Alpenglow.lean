import Svm.Spec.Block

/-!
# The Alpenglow block footer (SIMD-0326)

A block ends with a footer: the producer's timestamp and up to two kinds of
certificate, aggregate signatures by validators over earlier slots.
Applying it (Firedancer `apply_footer`, `src/flamenco/runtime/fd_runtime.c`,
and `src/flamenco/alpenglow/fd_alpenglow.c`; Agave
`block_component_processor`) sets the clock and updates the vote account of
every signer, so it is part of the bank hash.

What is modelled is the effect on accounts.  Supplied from outside, as
boundary inputs (`Footer`): which validators signed and their stake, the
total stake and the epoch's reward budget, the leader's vote account, and
the times attributed to the certified slots.  Not modelled: verification of
the certificates and of the producer time bounds (a block that fails them
is not part of the chain), and vote states other than V4. SIMD-0384's
consensus handoff is not replayed: the vote program reads the recorded
migration slot. The pinned Firedancer `alpenglow` feature-map entry likewise
explicitly excludes the Tower-to-Alpenglow migration itself.
-/

namespace Svm

/-- The reward certificate of a footer: validators attested to `slot`. -/
structure RewardCert where
  slot : Nat
  /-- Time attributed to `slot`, in nanoseconds. -/
  timeNanos : Int
  /-- Stake of the whole validator set of the slot's epoch. -/
  totalStake : Nat
  /-- `max_possible_validator_reward` and `slots_per_epoch` of the epoch
  inflation account. -/
  maxReward : Nat
  slotsPerEpoch : Nat
  /-- Epoch of the migration from tower consensus. -/
  migrationEpoch : Nat
  /-- Vote account and stake of each signer. -/
  signers : List (Pubkey × Nat)

/-- The finalization certificate of a footer. -/
structure FinalCert where
  slot : Nat
  timeNanos : Int
  signers : List Pubkey

/-- A certificate as the footer carries it: the slot it is about and who
signed, as ranks in the validator set of the slot's epoch (the positions of
the bits set in the certificate's bitmap). -/
structure Cert where
  slot : Nat
  ranks : List Nat

/-- A block footer. -/
structure Footer where
  producerTimeNanos : Nat
  reward : Option Cert := none
  final : Option Cert := none

/-- What applying a footer does besides setting the clock (Firedancer
`fd_alpenglow_rewards_plan_t`). -/
structure FooterPlan where
  /-- Vote account of the slot's leader. -/
  leaderVote : Pubkey
  reward : Option RewardCert := none
  final : Option FinalCert := none

namespace Alpenglow

open Vote (VoteState EpochCredits LandedVote)

/-- Address of the account that holds the last producer timestamp. -/
def clockAddress : Option Pubkey := do
  Pubkey.ofBytes? (← (List.range 256).reverse.findSome? fun bump =>
    derivePda Vote.alpenglowFeatureId #["alpenclock".toUTF8] (some (UInt8.ofNat bump)))

/-- Balance of the timestamp account: rent exemption of 8 bytes at the
default rent parameters. -/
def clockLamports : Nat := (128 + 8) * 3480 * 2

def u64Max : Nat := 2 ^ 64 - 1
def satAdd (a b : Nat) : Nat := min (a + b) u64Max

/-- The entry that separates tower credits from Alpenglow credits. -/
def marker : EpochCredits := { epoch := u64Max, credits := u64Max, prevCredits := u64Max }
def isMarker (c : EpochCredits) : Bool :=
  c.epoch == u64Max && c.credits == u64Max && c.prevCredits == u64Max

def trim (ec : Array EpochCredits) : Array EpochCredits :=
  ec.extract (ec.size - Vote.maxEpochCreditsHistory) ec.size

/-- Firedancer `credits_increment` (Agave `increment_credits` in
`vote_reward.rs`). -/
def creditsIncrement (ec : Array EpochCredits) (migrationEpoch epoch credits : Nat) :
    Array EpochCredits :=
  let ec := if epoch = migrationEpoch && !ec.any isMarker then ec.push marker else ec
  match ec.back? with
  | none => ec.push { epoch, credits, prevCredits := 0 }
  | some last =>
    if isMarker last then
      let tower := if ec.size ≥ 2 then (ec[ec.size - 2]!).credits else 0
      trim (ec.push { epoch, credits := satAdd credits tower, prevCredits := tower })
    else if last.epoch = epoch then
      ec.set! (ec.size - 1) { last with credits := satAdd last.credits credits }
    else if last.credits = last.prevCredits then
      ec.set! (ec.size - 1) { last with epoch, credits := satAdd last.credits credits }
    else
      trim (ec.push { epoch, credits := satAdd credits last.credits, prevCredits := last.credits })

def toI64 (n : Nat) : Int := if n < 2 ^ 63 then n else (n : Int) - 2 ^ 64
def ofI64 (i : Int) : Nat := (i % 2 ^ 64).toNat

/-- Firedancer `vs_maybe_update_votes`: the tower becomes one vote on the
latest slot known, and the timestamp advances. -/
def updateVotes (s : VoteState) (slot : Nat) (timeNanos : Int) : VoteState :=
  let latest := max slot (max ((s.votes.back?.map (·.slot)).getD 0) (s.rootSlot.getD 0))
  let ts := timeNanos.tdiv 1000000000
  let s := { s with votes := #[{ latency := 0, slot := latest, confirmations := 1 }] }
  if ts > toI64 s.lastTimestamp then { s with lastTimestampSlot := slot, lastTimestamp := ofI64 ts }
  else s

def updateRoot (s : VoteState) (root : Nat) : VoteState :=
  { s with rootSlot := some (max (s.rootSlot.getD root) root) }

inductive Opened where
  | state (a : Account) (s : VoteState)
  /-- The account is no initialized vote account; the signer is skipped. -/
  | skip
  | gap (what : Gap)

/-- Firedancer `vote_account_open`. -/
def openVote (b : SlotBank) (key : Pubkey) : Opened :=
  match b.account key with
  | none => .skip
  | some a =>
    if a.owner ≠ Pubkey.voteProgram then .skip
    else if a.data.size = Vote.stateV5Size then .gap .footerVoteV5
    else if a.data.size ≠ Vote.stateV4Size then
      if a.data.size = 3731 || a.data.size = 3762 then .gap .footerLegacyVote else .skip
    else match Vote.decode key a.data with
      | some (.current s) => .state a s
      | some .uninitialized | none => .skip
      | some (.legacy _) => .gap .footerLegacyVote
      | some .v5 => .gap .footerVoteV5

/-- Firedancer `vote_account_store`. -/
def storeVote (b : SlotBank) (key : Pubkey) (a : Account) (s : VoteState) : SlotBank :=
  let enc := s.encode
  let data := enc ++ ByteArray.mk (Array.replicate (a.data.size - enc.size) 0)
  b.put key { a with data, executable := false }

/-- Firedancer `signer_reward`: a signer's reward for the slot, split
between the signer and the leader (who gets the larger half). -/
def signerReward (c : RewardCert) (stake : Nat) : Nat × Nat :=
  let den := c.slotsPerEpoch * c.totalStake
  let reward := if den = 0 then 0 else c.maxReward * stake / den
  (reward / 2, reward - reward / 2)

def rewardUpdate (c : RewardCert) (epoch credits : Nat) (s : VoteState) : VoteState :=
  let s := updateVotes s c.slot c.timeNanos
  if credits = 0 then s
  else { s with epochCredits := creditsIncrement s.epochCredits c.migrationEpoch epoch credits }

def finalUpdate (c : FinalCert) (s : VoteState) : VoteState :=
  updateVotes (updateRoot s c.slot) c.slot c.timeNanos

/-- Firedancer `apply_footer_clock`. -/
def applyClock (b : SlotBank) (f : Footer) : Option SlotBank := do
  let old ← b.account Pubkey.sysvarClock
  if old.data.size < 40 then none
  let unix := f.producerTimeNanos / 1000000000
  let epochStart := if b.slot ≠ 0 && b.parentEpoch ≠ b.epoch then unix else loadLE old.data 8 8
  let b := b.setSysvar Pubkey.sysvarClock
    (SlotBank.le 8 b.slot ++ SlotBank.le 8 epochStart ++ SlotBank.le 8 b.epoch
      ++ SlotBank.le 8 (EpochSchedule.leaderScheduleEpochOf b.epochSchedule b.slot) ++ SlotBank.le 8 unix)
  let key ← clockAddress
  return b.putTracked key
    { lamports := clockLamports, data := SlotBank.le 8 f.producerTimeNanos
      owner := Pubkey.systemProgram, executable := false }

/-- Firedancer `fd_alpenglow_rewards_apply`: every signer's vote account
but the leader's, then the leader's, which also collects its share of each
reward. -/
def applyRewards (b : SlotBank) (f : FooterPlan) : Except Gap SlotBank := do
  let epoch := b.epoch
  let rewardSigners := (f.reward.map (·.signers)).getD []
  let finalSigners := (f.final.map (·.signers)).getD []
  let keys := (rewardSigners.map (·.1) ++ finalSigners).eraseDups.filter (· ≠ f.leaderVote)
  let mut b := b
  let mut leaderCredits := 0
  for key in keys do
    match openVote b key with
    | .gap what => throw what
    | .skip => pure ()
    | .state a s =>
      let mut s := s
      if let some c := f.reward then
        if let some (_, stake) := rewardSigners.find? (·.1 = key) then
          let (mine, leaders) := signerReward c stake
          leaderCredits := satAdd leaderCredits leaders
          s := rewardUpdate c epoch mine s
      if let some c := f.final then
        if finalSigners.contains key then s := finalUpdate c s
      b := storeVote b key a s
  -- The leader.
  let own : Option (RewardCert × Nat × Nat) := f.reward.bind fun c =>
    (rewardSigners.find? (·.1 = f.leaderVote)).map fun (_, stake) =>
      let (mine, leaders) := signerReward c stake
      (c, mine, leaders)
  let total := match own with
    | some (_, _, leaders) => satAdd leaderCredits leaders
    | none => leaderCredits
  let inFinal := f.final.filter fun _ => finalSigners.contains f.leaderVote
  if own.isNone && inFinal.isNone && total = 0 then return b
  match openVote b f.leaderVote with
  | .gap what => throw what
  | .skip => return b
  | .state a s =>
    let s := match own with
      | some (c, mine, _) => rewardUpdate c epoch mine s
      | none => s
    let s := match inFinal with
      | some c => finalUpdate c s
      | none => s
    let migrationEpoch := (f.reward.map (·.migrationEpoch)).getD u64Max
    let s := if total = 0 then s
      else { s with epochCredits := creditsIncrement s.epochCredits migrationEpoch epoch total }
    return storeVote b f.leaderVote a s

/-- Address of the account that holds the reward budget of the epoch
(Firedancer `fd_epoch_inflation_account_address`). -/
def inflationAddress : Option Pubkey := do
  Pubkey.ofBytes? (← (List.range 256).reverse.findSome? fun bump =>
    derivePda Vote.alpenglowFeatureId #["vote_reward_account".toUTF8] (some (UInt8.ofNat bump)))

/-- Firedancer `fd_epoch_inflation_account_read` and the choice of the
entry for `epoch`: `max_possible_validator_reward` and `slots_per_epoch`. -/
def rewardBudget (b : SlotBank) (epoch : Nat) : Option (Nat × Nat) := do
  let a ← b.account (← inflationAddress)
  let d := a.data
  if a.owner ≠ Pubkey.systemProgram || (d.size ≠ 25 && d.size ≠ 49) then none
  let hasPrev := d.get! 24
  if hasPrev > 1 || (hasPrev == 1) ≠ (d.size == 49) then none
  if loadLE d 16 8 = epoch then some (loadLE d 0 8, loadLE d 8 8)
  else if hasPrev == 1 && loadLE d 41 8 = epoch then some (loadLE d 25 8, loadLE d 33 8)
  else none

/-- A reward certificate is for the slot this many slots back
(`FD_NUM_SLOTS_FOR_REWARD`). -/
def rewardSlotDelta : Nat := 8

/-- Firedancer `slot_timestamp`: the producer's time, backdated by the
duration of the slots after `slot` up to the bank's. -/
def slotTime (b : SlotBank) (slot : Nat) (producerTimeNanos : Nat) : Int :=
  let dur := (List.range (b.slot - slot)).foldl (init := 0) fun acc i =>
    acc + (SlotParams.atSlot b.slotParamsDefault b.features b.epochSchedule (slot + 1 + i)).nsPerSlot
  (producerTimeNanos : Int) - (min dur u64Max : Nat)

/-- Lexicographic order on byte strings of equal length. -/
def bytesLt (a b : ByteArray) : Bool :=
  ((List.range (min a.size b.size)).findSome? fun i =>
    let x := a.get! i
    let y := b.get! i
    if x < y then some true else if x > y then some false else none).getD false

/-- Reject every participant in a duplicate BLS key or node identity.
Both uniqueness tests are over the same candidate set. -/
def uniqueRankCandidates (cands : List VoteStake) : List VoteStake :=
  cands.filter fun v =>
    (cands.filter fun w => w.blsPubkey = v.blsPubkey).length = 1
      && (cands.filter fun w => w.node = v.node).length = 1

/-- Firedancer `fd_vote_stakes_finalize`: the validators of an epoch in rank
order.  A validator takes part if it has stake and a valid BLS key, and
shares neither that key nor its identity with another such validator.  They
are ranked by stake, the larger first, then by BLS key. -/
def ranked (stakes : Array VoteStake) : Array VoteStake :=
  let cands := stakes.toList.filter fun v => v.stake ≠ 0 && v.blsPubkey.isSome
  ((uniqueRankCandidates cands).mergeSort fun a b =>
    a.stake > b.stake || (a.stake = b.stake &&
      !bytesLt (b.blsPubkey.getD .empty) (a.blsPubkey.getD .empty))).toArray

/-- The vote accounts and stakes of the validators at the given ranks. -/
def signersOf (validators : Array VoteStake) (ranks : List Nat) : List (Pubkey × Nat) :=
  ranks.filterMap fun r => validators[r]?.map fun v => (v.vote, v.stake)

/-- Firedancer `fd_alpenglow_rewards_plan`.  `none`: the footer is invalid.
An error names a modelling gap. -/
def plan (b : SlotBank) (f : Footer) : Except Gap (Option FooterPlan) := do
  let some leader := b.leader | throw .footerLeader
  -- The validator set of the epoch is the one its leader schedule is drawn
  -- from.
  let stakesFor (c : Cert) : Option (Array VoteStake) :=
    let e := EpochSchedule.epochOf b.epochSchedule c.slot
    if e == b.epoch then some b.leaderStakes else b.epochInputs.previousLeaders.lookup e
  let final ← f.final.mapM fun c => do
    let some stakes := stakesFor c | throw Gap.footerFinalEpoch
    pure ({ slot := c.slot, timeNanos := slotTime b c.slot f.producerTimeNanos
            signers := (signersOf (ranked stakes) c.ranks).map (·.1) } : FinalCert)
  let reward ← match f.reward with
    | none => pure (some none)
    | some c =>
      match Vote.migrationSlot b.account with
      | none => pure none
      | some migrationSlot =>
        if c.slot + rewardSlotDelta ≠ b.slot || c.slot ≤ migrationSlot then pure none
        else match rewardBudget b b.epoch with
          | none => pure none
          | some (maxReward, slotsPerEpoch) =>
            let some stakes := stakesFor c | throw .footerRewardEpoch
            let totalStake := stakes.foldl (· + ·.stake) 0
            if totalStake = 0 then pure none
            else pure (some (some
              { slot := c.slot, timeNanos := slotTime b c.slot f.producerTimeNanos, totalStake
                maxReward, slotsPerEpoch
                migrationEpoch := EpochSchedule.epochOf b.epochSchedule migrationSlot
                signers := signersOf (ranked stakes) c.ranks }))
  let some reward := reward | return none
  return some { leaderVote := leader.vote, reward, final }

/-- Firedancer `apply_footer` without certificate signature verification.
An unusable clock prevents evaluation; a rejected reward plan invalidates the block. -/
def apply (b : SlotBank) (f : Footer) : BlockResult SlotBank := do
  let some b := applyClock b f | throw (.gap .footerClock)
  let some p ← (plan b f).mapError .gap | throw (.failed .invalidRewardCertificate)
  (applyRewards b p).mapError .gap

end Alpenglow
end Svm
