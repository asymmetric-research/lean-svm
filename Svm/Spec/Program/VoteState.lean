import Svm.Spec.Program.System

/-!
# Vote account state

Models: Firedancer `src/flamenco/runtime/program/vote/fd_vote_codec.c`
(`fd_vote_state_versioned_deserialize`, `fd_vote_state_versioned_serialize`),
`fd_vote_state_versioned.c` (`fd_vsv_try_convert_to_v4`).
Agave / solana-sdk: `vote-interface/src/state` (`VoteStateVersions`,
`VoteStateV4`), `programs/vote/src/vote_state/handler.rs`.

A vote account holds a bincode `VoteStateVersions`.  The program reads
every older version and converts it to the current one (V4) before
acting, and it only ever writes V4, so the model has a single state type:
decoding performs the conversion and remembers which version was read.

Not modelled: the V5 state of SIMD-0674 (`validator_location_registration`,
which has no feature account on mainnet).  A well-sized V5 account is
reported as a modelling gap by the program.
-/

namespace Svm.Vote

open _root_.Svm.System (Rd)

/-- `MAX_LOCKOUT_HISTORY`. -/
def maxLockoutHistory : Nat := 31
/-- `MAX_EPOCH_CREDITS_HISTORY`. -/
def maxEpochCreditsHistory : Nat := 64
/-- `MAX_AUTHORIZED_VOTERS`: how many entries a stored state may have. -/
def maxAuthorizedVoters : Nat := 4
/-- Size of a V4 (and V3) vote account. -/
def stateV4Size : Nat := 3762
/-- Size of a V5 vote account. -/
def stateV5Size : Nat := 951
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

def u8 (r : Rd) : Option (Nat × Rd) := (r.take 1).map fun (x, r) => (loadLE x 0 1, r)
def u16 (r : Rd) : Option (Nat × Rd) := (r.take 2).map fun (x, r) => (loadLE x 0 2, r)

/-- A bincode `bool` or `Option` tag: only 0 and 1 are accepted. -/
def flag (r : Rd) : Option (Bool × Rd) := do
  let (x, r) ← u8 r
  if x > 1 then none
  return (x == 1, r)

/-- `n` items in sequence. -/
def many (item : Rd → Option (α × Rd)) : Nat → Rd → Option (Array α × Rd)
  | 0, r => some (#[], r)
  | n + 1, r => do
    let (xs, r) ← many item n r
    let (x, r) ← item r
    return (xs.push x, r)

/-- A `u64` length of at most `max`, then that many items. -/
def vec (max : Nat) (item : Rd → Option (α × Rd)) (r : Rd) : Option (Array α × Rd) := do
  let (n, r) ← r.u64
  if n > max then none
  many item n r

/-- `Option<u64>`. -/
def optU64 (r : Rd) : Option (Option Nat × Rd) := do
  let (some?, r) ← flag r
  if !some? then return (none, r)
  let (x, r) ← r.u64
  return (some x, r)

/-- A `LandedVote`; V1.14.11 stores bare lockouts, without the latency. -/
def landedVote (bare : Bool) (r : Rd) : Option (LandedVote × Rd) := do
  let (latency, r) ← if bare then pure (0, r) else u8 r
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
  let (votes, r) ← vec maxLockoutHistory (landedVote bare) r
  let (rootSlot, r) ← optU64 r
  let (voters, r) ← vec maxAuthorizedVoters voter r
  -- Prior voters: a ring of 32 (pubkey, epoch, epoch), its index, and a flag.
  let r ← if priorVoters then do
      let (_, r) ← r.take (32 * 48 + 8)
      let (_, r) ← flag r
      pure r
    else pure r
  let (credits, r) ← vec maxEpochCreditsHistory epochCredits r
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
    let (commission, r) ← Dec.u8 r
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
    let (irBps, r) ← Dec.u16 r
    let (brBps, r) ← Dec.u16 r
    let (pending, r) ← r.u64
    let (hasBls, r) ← Dec.flag r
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

/-- `n` little-endian bytes of `v`. -/
def le (n v : Nat) : ByteArray := storeLE (ByteArray.mk (Array.replicate n 0)) 0 v n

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
