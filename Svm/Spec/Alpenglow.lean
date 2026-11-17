import Svm.Spec.Block

/-!
# The Alpenglow block footer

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
is not part of the chain), and vote states other than V4.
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

structure Footer where
  producerTimeNanos : Nat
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
  | gap (what : String)

/-- Firedancer `vote_account_open`. -/
def openVote (b : SlotBank) (key : Pubkey) : Opened :=
  match b.account key with
  | none => .skip
  | some a =>
    if a.owner ≠ Pubkey.voteProgram then .skip
    else if a.data.size = Vote.stateV5Size then .gap "V5 vote state in a footer"
    else if a.data.size ≠ Vote.stateV4Size then
      if a.data.size = 3731 || a.data.size = 3762 then .gap "legacy vote state in a footer" else .skip
    else match Vote.decode key a.data with
      | some (.current s) => .state a s
      | some .uninitialized | none => .skip
      | some (.legacy _) => .gap "legacy vote state in a footer"
      | some .v5 => .gap "V5 vote state in a footer"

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
def applyRewards (b : SlotBank) (f : Footer) : Except String SlotBank := do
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

/-- Firedancer `apply_footer` without certificate verification.  An error
names a modelling gap; `none` is a bank without a usable clock. -/
def apply (b : SlotBank) (f : Footer) : Except String (Option SlotBank) := do
  match applyClock b f with
  | none => return none
  | some b => return some (← applyRewards b f)

end Alpenglow
end Svm
