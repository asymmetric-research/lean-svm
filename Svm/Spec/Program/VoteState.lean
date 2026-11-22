import Svm.Spec.Codec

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

/-- In V4 the pending rewards follow the discriminant, four pubkeys and two u16
commissions.  `Svm.Proof.Lib.VoteState` proves that they are the codec's
`pendingDelegatorRewards`. -/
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

/-! ## Layout -/

namespace Layout
open Codec

/-- `LandedVote`: the latency, then the `Lockout` (slot and confirmation count). -/
def landedVote : Codec LandedVote := record do
  let latency ← field (·.latency) u8
  let slot ← field (·.slot) u64
  let confirmations ← field (·.confirmations) u32
  return { latency, slot, confirmations }

/-- A bare `Lockout`, as V1.14.11 stores its votes: the latency reads as 0. -/
def lockout : Codec LandedVote := record do
  let slot ← field (·.slot) u64
  let confirmations ← field (·.confirmations) u32
  return { latency := 0, slot, confirmations }

/-- `AuthorizedVoters`: (epoch, voter) entries, read into an epoch-sorted map. -/
def voters : Codec (List (Nat × Pubkey)) :=
  (vec maxAuthorizedVoters (u64.prod key)).map (·.foldl (fun m (e, k) => insertVoter m e k) []) (·.toArray)

def epochCredits : Codec EpochCredits := record do
  let epoch ← field (·.epoch) u64
  let credits ← field (·.credits) u64
  let prevCredits ← field (·.prevCredits) u64
  return { epoch, credits, prevCredits }

/-- `prior_voters`: a ring of 32 (voter, start epoch, end epoch), its index
and its empty flag.  V4 has no prior voters, so the conversion drops them;
they are written as zeros and an empty ring. -/
def priorVoters : Codec Unit := ((skip (32 * 48 + 8)).prod bool).map (fun _ => ()) fun () => ((), true)

/-- `VoteState1_14_11` (`bare` lockouts) and `VoteStateV3`, as far as V4 keeps them. -/
structure Legacy where
  node : Pubkey
  withdrawer : Pubkey
  commission : Nat
  votes : Array LandedVote
  rootSlot : Option Nat
  authorizedVoters : List (Nat × Pubkey)
  epochCredits : Array EpochCredits
  lastTimestampSlot : Nat
  lastTimestamp : Nat

def legacy (bare : Bool) : Codec Legacy := record do
  let node ← field (·.node) key
  let withdrawer ← field (·.withdrawer) key
  let commission ← field (·.commission) u8
  let votes ← field (·.votes) (vec maxLockoutHistory (if bare then lockout else landedVote))
  let rootSlot ← field (·.rootSlot) (option u64)
  let authorizedVoters ← field (·.authorizedVoters) voters
  field (fun _ => ()) priorVoters
  let epochCredits ← field (·.epochCredits) (vec maxEpochCreditsHistory epochCredits)
  let lastTimestampSlot ← field (·.lastTimestampSlot) u64
  let lastTimestamp ← field (·.lastTimestamp) u64
  return { node, withdrawer, commission, votes, rootSlot, authorizedVoters, epochCredits,
           lastTimestampSlot, lastTimestamp }

/-- `VoteStateV4`. -/
def v4 : Codec VoteState := record do
  let nodePubkey ← field (·.nodePubkey) key
  let authorizedWithdrawer ← field (·.authorizedWithdrawer) key
  let inflationRewardsCollector ← field (·.inflationRewardsCollector) key
  let blockRevenueCollector ← field (·.blockRevenueCollector) key
  let inflationRewardsCommissionBps ← field (·.inflationRewardsCommissionBps) u16
  let blockRevenueCommissionBps ← field (·.blockRevenueCommissionBps) u16
  let pendingDelegatorRewards ← field (·.pendingDelegatorRewards) u64
  let blsPubkey ← field (·.blsPubkey) (option (bytes blsPubkeySize))
  let votes ← field (·.votes) (vec maxLockoutHistory landedVote)
  let rootSlot ← field (·.rootSlot) (option u64)
  let authorizedVoters ← field (·.authorizedVoters) voters
  let epochCredits ← field (·.epochCredits) (vec maxEpochCreditsHistory epochCredits)
  let lastTimestampSlot ← field (·.lastTimestampSlot) u64
  let lastTimestamp ← field (·.lastTimestamp) u64
  return { nodePubkey, authorizedWithdrawer, inflationRewardsCollector, blockRevenueCollector,
           inflationRewardsCommissionBps, blockRevenueCommissionBps, pendingDelegatorRewards, blsPubkey,
           votes, rootSlot, authorizedVoters, epochCredits, lastTimestampSlot, lastTimestamp }

/-- Firedancer `fd_vsv_try_convert_to_v4` for an older state: the vote
account collects inflation rewards, the node collects block revenue, and
the whole-percent commission becomes basis points. -/
def Legacy.toV4 (voteKey : Pubkey) (s : Legacy) : VoteState :=
  { nodePubkey := s.node, authorizedWithdrawer := s.withdrawer
    inflationRewardsCollector := voteKey, blockRevenueCollector := s.node
    inflationRewardsCommissionBps := s.commission * 100
    blockRevenueCommissionBps := defaultBlockRevenueCommissionBps
    votes := s.votes, rootSlot := s.rootSlot, authorizedVoters := s.authorizedVoters
    epochCredits := s.epochCredits, lastTimestampSlot := s.lastTimestampSlot, lastTimestamp := s.lastTimestamp }

end Layout

/-- Firedancer `fd_vote_state_versioned_deserialize` followed by
`fd_vsv_try_convert_to_v4`.  Trailing bytes are ignored. -/
def decode (voteKey : Pubkey) (d : ByteArray) : Option Versioned := do
  let r : Rd := { b := d }
  let (kind, r) ← Codec.u32.dec r
  match kind with
  | 0 => return .uninitialized
  | 1 | 2 =>
    let (s, _) ← (Layout.legacy (kind == 1)).dec r
    return .legacy (s.toV4 voteKey)
  | 3 =>
    let (s, _) ← Layout.v4.dec r
    return .current s
  | 4 => if d.size = stateV5Size then return .v5 else none
  | _ => none

/-- Firedancer `fd_vote_state_versioned_serialize` for V4. -/
def VoteState.encode (s : VoteState) : ByteArray := Codec.u32.enc 3 ++ Layout.v4.enc s

end Svm.Vote
