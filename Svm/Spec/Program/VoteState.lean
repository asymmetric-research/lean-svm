import Svm.Spec.Bincode

/-!
# Vote account state

Models: Firedancer `src/flamenco/runtime/program/vote/fd_vote_codec.c`
(`fd_vote_state_versioned_deserialize`, `fd_vote_state_versioned_serialize`),
`fd_vote_state_versioned.c` (`fd_vsv_try_convert_to_v4`).
Agave / solana-sdk: `vote-interface/src/state` (`VoteStateVersions`,
`VoteStateV4`), `programs/vote/src/vote_state/handler.rs`.

A vote account holds a bincode `VoteStateVersions`.  The program reads
every older version and converts it to the SIMD-0185 V4 layout before
acting, and it only ever writes V4, so the model has a single state type:
decoding performs the conversion and remembers which version was read.

Not modelled: the V5 state of SIMD-0674 (`validator_location_registration`,
which has no feature account on mainnet).  A well-sized V5 account is
reported as a modelling gap by the program.
-/

namespace Svm.Vote

open Bincode

/-- `MAX_LOCKOUT_HISTORY`. -/
def maxLockoutHistory : Nat := 31
/-- `MAX_EPOCH_CREDITS_HISTORY`. -/
def maxEpochCreditsHistory : Nat := 64
/-- `MAX_AUTHORIZED_VOTERS`: how many entries a stored state may have. -/
def maxAuthorizedVoters : Nat := 4
/-- Size of a V1.14.11 vote account (`FD_VOTE_STATE_V2_SZ`). -/
def stateV2Size : Nat := 3731
/-- Size of a V4 (and V3) vote account. -/
def stateV4Size : Nat := 3762
/-- Size of a V5 vote account. -/
def stateV5Size : Nat := 951

/-- In V4 the pending rewards follow the discriminant, four pubkeys and two u16 commissions. -/
def v4PendingRewardsOffset (data : ByteArray) : Option Nat :=
  if data.size == stateV4Size && loadLE data 0 4 == 3 then some (4 + 4 * 32 + 2 * 2) else none

/-- Firedancer `pending_delegator_rewards_off`. Fee deposits also support V5. -/
def pendingDelegatorRewardsOffset (data : ByteArray) : Option Nat :=
  if data.size == stateV5Size && loadLE data 0 4 == 4 then some 144 else v4PendingRewardsOffset data

/-- `FD_VOTE_DEFAULT_BLOCK_REVENUE_COMMISSION_BPS`. -/
def defaultBlockRevenueCommissionBps : Nat := 10000
/-- Compressed BLS12-381 public key. -/
def blsPubkeySize : Nat := 48
/-- Compressed BLS12-381 proof of possession. -/
def blsProofSize : Nat := 96

/-- A vote with its lockout: the validator may not vote for a conflicting
fork until `slot + 2 ^ confirmations`.  `latency` is how many slots after
`slot` the vote landed (0 = unknown). -/
structure LandedVote where
  latency : Nat
  slot : Nat
  confirmations : Nat
  deriving Inhabited, BEq

structure EpochCredits where
  epoch : Nat
  credits : Nat
  prevCredits : Nat
  deriving Inhabited, BEq

/-- `VoteStateV4`. -/
structure VoteState where
  nodePubkey : Pubkey
  authorizedWithdrawer : Pubkey
  inflationRewardsCollector : Pubkey
  blockRevenueCollector : Pubkey
  inflationRewardsCommissionBps : Nat
  blockRevenueCommissionBps : Nat
  pendingDelegatorRewards : Nat := 0
  blsPubkey : Option ByteArray := none
  /-- The tower, oldest vote first. -/
  votes : Array LandedVote := #[]
  rootSlot : Option Nat := none
  /-- Epoch from which each voter is authorized, ascending, one entry per
  epoch. -/
  authorizedVoters : List (Nat × Pubkey) := []
  epochCredits : Array EpochCredits := #[]
  lastTimestampSlot : Nat := 0
  /-- Unix timestamp as stored (two's complement `i64`). -/
  lastTimestamp : Nat := 0

/-- What a vote account's data decodes to. -/
inductive Versioned where
  | uninitialized
  /-- A V1.14.11 or V3 state, converted to V4. -/
  | legacy (s : VoteState)
  | current (s : VoteState)
  /-- A V5 state (not modelled). -/
  | v5

/-- Insert into the authorized voters map; an entry for the same epoch is
replaced. -/
def insertVoter : List (Nat × Pubkey) → Nat → Pubkey → List (Nat × Pubkey)
  | [], epoch, k => [(epoch, k)]
  | (e, x) :: rest, epoch, k =>
    if epoch < e then (epoch, k) :: (e, x) :: rest
    else if epoch = e then (epoch, k) :: rest
    else (e, x) :: insertVoter rest epoch k

/-! ## Decoding -/

namespace Dec

/-- A `LandedVote`; V1.14.11 stores bare lockouts, without the latency. -/
def landedVote (bare : Bool) (r : Rd) : Option (LandedVote × Rd) := do
  let (latency, r) ← if bare then pure (0, r) else r.u8
  let (slot, r) ← r.u64
  let (confirmations, r) ← r.u32
  return ({ latency, slot, confirmations }, r)

def voter (r : Rd) : Option ((Nat × Pubkey) × Rd) := do
  let (epoch, r) ← r.u64
  let (k, r) ← r.key
  return ((epoch, k), r)

def epochCredits (r : Rd) : Option (EpochCredits × Rd) := do
  let (epoch, r) ← r.u64
  let (credits, r) ← r.u64
  let (prevCredits, r) ← r.u64
  return ({ epoch, credits, prevCredits }, r)

/-- The fields every version ends with (V4 has no prior voters). -/
def tail (bare priorVoters : Bool) (r : Rd) :
    Option (Array LandedVote × Option Nat × List (Nat × Pubkey) × Array EpochCredits × Nat × Nat) := do
  let (votes, r) ← Rd.vec maxLockoutHistory (landedVote bare) r
  let (rootSlot, r) ← r.optU64
  let (voters, r) ← Rd.vec maxAuthorizedVoters voter r
  -- Prior voters: a ring of 32 (pubkey, epoch, epoch), its index, and a flag.
  let r ← if priorVoters then do
      let (_, r) ← r.take (32 * 48 + 8)
      let (_, r) ← r.flag
      pure r
    else pure r
  let (credits, r) ← Rd.vec maxEpochCreditsHistory epochCredits r
  let (tsSlot, r) ← r.u64
  let (ts, _) ← r.u64
  return (votes, rootSlot, voters.foldl (fun m (e, k) => insertVoter m e k) [], credits, tsSlot, ts)

end Dec

/-- Firedancer `fd_vote_state_versioned_deserialize` followed by
`fd_vsv_try_convert_to_v4`: an older state gets the vote account as
inflation rewards collector, the node as block revenue collector, and
whole-percent commission.  Trailing bytes are ignored. -/
def decode (voteKey : Pubkey) (d : ByteArray) : Option Versioned := do
  let r : Rd := { b := d }
  let (kind, r) ← r.u32
  match kind with
  | 0 => return .uninitialized
  | 1 | 2 =>
    let (node, r) ← r.key
    let (withdrawer, r) ← r.key
    let (commission, r) ← r.u8
    let (votes, rootSlot, authorizedVoters, epochCredits, lastTimestampSlot, lastTimestamp) ←
      Dec.tail (kind == 1) true r
    return .legacy
      { nodePubkey := node, authorizedWithdrawer := withdrawer
        inflationRewardsCollector := voteKey, blockRevenueCollector := node
        inflationRewardsCommissionBps := commission * 100
        blockRevenueCommissionBps := defaultBlockRevenueCommissionBps
        votes, rootSlot, authorizedVoters, epochCredits, lastTimestampSlot, lastTimestamp }
  | 3 =>
    let (node, r) ← r.key
    let (withdrawer, r) ← r.key
    let (irc, r) ← r.key
    let (brc, r) ← r.key
    let (irBps, r) ← r.u16
    let (brBps, r) ← r.u16
    let (pending, r) ← r.u64
    let (hasBls, r) ← r.flag
    let (bls, r) ← if hasBls then (r.take blsPubkeySize).map fun (x, r) => (some x, r)
      else pure (none, r)
    let (votes, rootSlot, authorizedVoters, epochCredits, lastTimestampSlot, lastTimestamp) ←
      Dec.tail false false r
    return .current
      { nodePubkey := node, authorizedWithdrawer := withdrawer
        inflationRewardsCollector := irc, blockRevenueCollector := brc
        inflationRewardsCommissionBps := irBps, blockRevenueCommissionBps := brBps
        pendingDelegatorRewards := pending, blsPubkey := bls
        votes, rootSlot, authorizedVoters, epochCredits, lastTimestampSlot, lastTimestamp }
  | 4 => if d.size = stateV5Size then return .v5 else none
  | _ => none

/-! ## Encoding -/

export Bytes (le)

/-- Firedancer `fd_vote_state_versioned_serialize` for V4. -/
def VoteState.encode (s : VoteState) : ByteArray :=
  let cat (xs : List ByteArray) : ByteArray := xs.foldl (· ++ ·) ByteArray.empty
  le 4 3 ++ s.nodePubkey.bytes ++ s.authorizedWithdrawer.bytes
    ++ s.inflationRewardsCollector.bytes ++ s.blockRevenueCollector.bytes
    ++ le 2 s.inflationRewardsCommissionBps ++ le 2 s.blockRevenueCommissionBps
    ++ le 8 s.pendingDelegatorRewards
    ++ (match s.blsPubkey with | some k => le 1 1 ++ k | none => le 1 0)
    ++ le 8 s.votes.size
    ++ cat (s.votes.toList.map fun v => le 1 v.latency ++ le 8 v.slot ++ le 4 v.confirmations)
    ++ (match s.rootSlot with | some x => le 1 1 ++ le 8 x | none => le 1 0)
    ++ le 8 s.authorizedVoters.length
    ++ cat (s.authorizedVoters.map fun (e, k) => le 8 e ++ k.bytes)
    ++ le 8 s.epochCredits.size
    ++ cat (s.epochCredits.toList.map fun c => le 8 c.epoch ++ le 8 c.credits ++ le 8 c.prevCredits)
    ++ le 8 s.lastTimestampSlot ++ le 8 s.lastTimestamp

end Svm.Vote
