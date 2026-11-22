import Svm.Spec.Program.System
import Svm.Spec.Program.VoteState
import Svm.Spec.Syscall.Pda
import Svm.Spec.Features
import Svm.Spec.Crypto.Bls12381Sig

/-!
# Vote program

Models: Firedancer `src/flamenco/runtime/program/fd_vote_program.c`,
`vote/fd_vote_state_versioned.c`, `vote/fd_vote_state_v4.c`,
`vote/fd_authorized_voters.c`, `vote/fd_vote_utils.c`, and the instruction
decoder in `vote/fd_vote_codec.c`.
Agave: `programs/vote/src/vote_processor.rs`, `programs/vote/src/vote_state`,
solana-sdk `vote-interface`.

A vote account records a validator's tower: the slots it voted for, each
with a lockout that doubles every time a later vote confirms it.  When a
vote reaches the maximum depth it becomes the root and earns credits.
The program checks every vote against the `SlotHashes` sysvar, so a
validator can only vote for slots of the fork the transaction lands on.

Mainnet baseline (see `Svm/Spec/Mainnet.lean`): `delay_commission_updates`,
`commission_rate_in_basis_points` and
`bls_pubkey_management_in_vote_account` are assumed active.

Not modelled, reported as gaps: the V5 vote state and `UpdateLocation`
(SIMD-0674).
-/

namespace Svm.Vote

open Bincode

/-! ## Instructions -/

inductive Authorize where
  | voter
  | withdrawer
  | voterWithBls (pubkey proof : ByteArray)

/-- The revenue stream a commission instruction configures (Firedancer
`fd_commission_kind`). -/
inductive CommissionKind where
  | inflationRewards
  | blockRevenue
  deriving DecidableEq

/-- A proposed tower: `VoteStateUpdate` and `TowerSync`, in either
encoding. -/
structure TowerUpdate where
  /-- Latency 0: it is assigned when the vote lands. -/
  lockouts : Array LandedVote
  root : Option Nat
  hash : ByteArray
  timestamp : Option Nat

inductive Instruction where
  | initializeAccount (node voter withdrawer : Pubkey) (commission : Nat)
  | authorize (key : Pubkey) (kind : Authorize)
  /-- `Vote` and `VoteSwitch`. -/
  | vote (slots : Array Nat) (hash : ByteArray) (timestamp : Option Nat)
  | withdraw (lamports : Nat)
  | updateValidatorIdentity
  | updateCommission (commission : Nat)
  | authorizeChecked (kind : Authorize)
  /-- `UpdateVoteState`, `CompactUpdateVoteState` and their switch variants. -/
  | updateVoteState (u : TowerUpdate)
  | authorizeWithSeed (kind : Authorize) (owner : Pubkey) (seed : ByteArray) (newAuthority : Pubkey)
  | authorizeCheckedWithSeed (kind : Authorize) (owner : Pubkey) (seed : ByteArray)
  /-- `TowerSync` and `TowerSyncSwitch`. -/
  | towerSync (u : TowerUpdate)
  | initializeAccountV2
  | updateCommissionCollector (kind : CommissionKind)
  | updateCommissionBps (bps : Nat) (kind : CommissionKind)
  | depositDelegatorRewards
  | updateLocation

/-! ## Instruction layout -/

section
open Codec

/-- `VoteAuthorize`: the BLS variant carries the key and its proof of possession. -/
def authorizeCodec : Codec Authorize := variants u32 [
  ⟨0, unit, fun () => .voter, fun | .voter => some () | _ => none⟩,
  ⟨1, unit, fun () => .withdrawer, fun | .withdrawer => some () | _ => none⟩,
  ⟨2, (bytes blsPubkeySize).prod (bytes blsProofSize), fun (pk, proof) => .voterWithBls pk proof,
    fun | .voterWithBls pk proof => some (pk, proof) | _ => none⟩]

/-- `CommissionKind`: a `u32` discriminant. -/
def commissionKindCodec : Codec CommissionKind := variants u32 [
  ⟨0, unit, fun () => .inflationRewards, fun | .inflationRewards => some () | _ => none⟩,
  ⟨1, unit, fun () => .blockRevenue, fun | .blockRevenue => some () | _ => none⟩]

/-- `Option<i64>`, kept as the raw `u64`. -/
def timestampCodec : Codec (Option Nat) := option u64

/-- `Vote`: slots, bank hash, optional timestamp. -/
def voteCodec : Codec (Array Nat × ByteArray × Option Nat) := (vec 154 u64).prod ((bytes 32).prod timestampCodec)

/-- `VoteStateUpdate`. -/
def towerUpdateCodec : Codec TowerUpdate := record do
  let lockouts ← field (·.lockouts) (vec 102 Layout.lockout)
  let root ← field (·.root) (option u64)
  let hash ← field (·.hash) (bytes 32)
  let timestamp ← field (·.timestamp) timestampCodec
  return { lockouts, root, hash, timestamp }

/-- Lockouts stored as slot offsets from the previous lockout (or the
root); the sums must fit in a `u64`. -/
def readOffsets : Nat → Nat → Array LandedVote → Rd → Option (Array LandedVote × Rd)
  | 0, _, acc, r => some (acc, r)
  | n + 1, slot, acc, r => do
    let (off, r) ← r.varint
    let (confirmations, r) ← r.u8
    let slot := slot + off
    if slot ≥ 2 ^ 64 then none
    readOffsets n slot (acc.push { latency := 0, slot, confirmations }) r

/-- `n` lockouts, each a LEB128 slot offset from the one before (the first
from `base`) and a one-byte confirmation count. -/
def offsetsCodec (base n : Nat) : Codec (Array LandedVote) where
  enc ls := (ls.foldl (init := (ByteArray.empty, base)) fun (b, prev) l =>
    (b ++ varint.enc (l.slot - prev) ++ u8.enc l.confirmations, l.slot)).1
  dec := readOffsets n base #[]

/-- The compact encoding shared by `CompactUpdateVoteState` and `TowerSync`:
a root of `u64::MAX` means no root, and the lockouts are counted with a
compact `u16` of at most 616 and stored as offsets. -/
def compactTowerUpdateCodec : Codec TowerUpdate := record do
  let root ← field (·.root) (u64.map (fun r => if r = 2 ^ 64 - 1 then none else some r) (·.getD (2 ^ 64 - 1)))
  let n ← field (·.lockouts.size) (compactU16.filter (· ≤ 616))
  let lockouts ← field (·.lockouts) (offsetsCodec (root.getD 0) n)
  let hash ← field (·.hash) (bytes 32)
  let timestamp ← field (·.timestamp) timestampCodec
  return { lockouts, root, hash, timestamp }

/-- bincode `VoteInstruction`.  The switch variants and the compact
`VoteStateUpdate` decode to the same instructions as their plain forms and are
never written. -/
def instrCodec : Codec Instruction := variants u32 [
  ⟨0, key.prod (key.prod (key.prod u8)), fun (n, v, w, c) => .initializeAccount n v w c,
    fun | .initializeAccount n v w c => some (n, v, w, c) | _ => none⟩,
  ⟨1, key.prod authorizeCodec, fun (k, a) => .authorize k a, fun | .authorize k a => some (k, a) | _ => none⟩,
  ⟨2, voteCodec, fun (s, h, t) => .vote s h t, fun | .vote s h t => some (s, h, t) | _ => none⟩,
  ⟨3, u64, .withdraw, fun | .withdraw l => some l | _ => none⟩,
  ⟨4, unit, fun () => .updateValidatorIdentity, fun | .updateValidatorIdentity => some () | _ => none⟩,
  ⟨5, u8, .updateCommission, fun | .updateCommission c => some c | _ => none⟩,
  ⟨6, voteCodec.prod (skip 32), fun ((s, h, t), ()) => .vote s h t, fun _ => none⟩,
  ⟨7, authorizeCodec, .authorizeChecked, fun | .authorizeChecked a => some a | _ => none⟩,
  ⟨8, towerUpdateCodec, .updateVoteState, fun | .updateVoteState u => some u | _ => none⟩,
  ⟨9, towerUpdateCodec.prod (skip 32), fun (u, ()) => .updateVoteState u, fun _ => none⟩,
  ⟨10, authorizeCodec.prod (key.prod (str.prod key)), fun (a, o, s, k) => .authorizeWithSeed a o s k,
    fun | .authorizeWithSeed a o s k => some (a, o, s, k) | _ => none⟩,
  ⟨11, authorizeCodec.prod (key.prod str), fun (a, o, s) => .authorizeCheckedWithSeed a o s,
    fun | .authorizeCheckedWithSeed a o s => some (a, o, s) | _ => none⟩,
  ⟨12, compactTowerUpdateCodec, .updateVoteState, fun _ => none⟩,
  ⟨13, compactTowerUpdateCodec.prod (skip 32), fun (u, ()) => .updateVoteState u, fun _ => none⟩,
  -- `TowerSync`: the block id, and the switch proof's hash, are not kept.
  ⟨14, compactTowerUpdateCodec.prod (skip 32), fun (u, ()) => .towerSync u,
    fun | .towerSync u => some (u, ()) | _ => none⟩,
  ⟨15, compactTowerUpdateCodec.prod (skip 64), fun (u, ()) => .towerSync u, fun _ => none⟩,
  ⟨16, skip (32 + 32 + blsPubkeySize + blsProofSize + 32 + 2 + 32 + 2 + 32), fun () => .initializeAccountV2,
    fun | .initializeAccountV2 => some () | _ => none⟩,
  ⟨17, commissionKindCodec, .updateCommissionCollector, fun | .updateCommissionCollector k => some k | _ => none⟩,
  ⟨18, u16.prod commissionKindCodec, fun (b, k) => .updateCommissionBps b k,
    fun | .updateCommissionBps b k => some (b, k) | _ => none⟩,
  ⟨19, skip 8, fun () => .depositDelegatorRewards, fun | .depositDelegatorRewards => some () | _ => none⟩,
  ⟨20, skip 12, fun () => .updateLocation, fun | .updateLocation => some () | _ => none⟩]

end

/-- Firedancer `fd_vote_instruction_deserialize`: only the first 1232 bytes
are read, trailing bytes are ignored. -/
def decodeInstr (data : ByteArray) : Option Instruction :=
  instrCodec.decode (data.extract 0 System.packetDataSize)

/-! ## Errors -/

/-- `VoteError` codes, returned as custom errors. -/
def errVoteTooOld : U32 := 0
def errSlotsMismatch : U32 := 1
def errSlotHashMismatch : U32 := 2
def errEmptySlots : U32 := 3
def errTimestampTooOld : U32 := 4
def errTooSoonToReauthorize : U32 := 5
def errLockoutConflict : U32 := 6
def errNewVoteStateLockoutMismatch : U32 := 7
def errSlotsNotOrdered : U32 := 8
def errConfirmationsNotOrdered : U32 := 9
def errZeroConfirmations : U32 := 10
def errConfirmationTooLarge : U32 := 11
def errRootRollBack : U32 := 12
def errConfirmationRollBack : U32 := 13
def errSlotSmallerThanRoot : U32 := 14
def errTooManyVotes : U32 := 15
def errVotesTooOldAllFiltered : U32 := 16
def errRootOnDifferentFork : U32 := 17
def errActiveVoteAccountClose : U32 := 18

/-! ## Tower rules -/

/-- SIMD-0033's selected schedule says 8 credits within two slots. The
deployed `VOTE_CREDITS_MAXIMUM_PER_SLOT` is 16 in both Firedancer
(`fd_vote_program.h`) and Agave's `solana-vote-interface`; use 16 here. -/
def maxCreditsPerSlot : Nat := 16
/-- `VOTE_CREDITS_GRACE_SLOTS`. -/
def creditsGraceSlots : Nat := 2

/-- Last slot at which a vote still locks its validator out: the vote slot
plus `2 ^ confirmations`, saturating (Firedancer
`fd_vote_lockout_last_locked_out_slot`). -/
def lastLockedOutSlot (v : LandedVote) : Nat :=
  min (v.slot + 2 ^ min v.confirmations maxLockoutHistory) (2 ^ 64 - 1)

/-- Firedancer `fd_vote_compute_vote_latency`. -/
def voteLatency (votedSlot currentSlot : Nat) : Nat := min (currentSlot - votedSlot) 255

/-- Firedancer `fd_vote_credits_for_vote_at_index`: full credits for a vote
that landed within the grace period, one less per slot after that, at
least one. -/
def creditsForVote (votes : Array LandedVote) (i : Nat) : Nat :=
  let latency := (votes[i]?.map (·.latency)).getD 0
  if latency = 0 then 1
  else if latency ≤ creditsGraceSlots then maxCreditsPerSlot
  else
    let diff := latency - creditsGraceSlots
    if diff ≥ maxCreditsPerSlot then 1 else maxCreditsPerSlot - diff

/-- Firedancer `fd_vsv_increment_credits`: add credits to the entry of the
current epoch, starting that entry first if the epoch changed. -/
def incrementCredits (ec : Array EpochCredits) (epoch credits : Nat) : Array EpochCredits :=
  let ec : Array EpochCredits :=
    match ec.back? with
    | none => #[{ epoch, credits := 0, prevCredits := 0 }]
    | some last =>
      if epoch ≠ last.epoch then
        if last.credits ≠ last.prevCredits then
          let ec := if ec.size ≥ maxEpochCreditsHistory then ec.extract 1 ec.size else ec
          ec.push { epoch, credits := last.credits, prevCredits := last.credits }
        else
          let ec := ec.set! (ec.size - 1) { last with epoch }
          if ec.size > maxEpochCreditsHistory then ec.extract 1 ec.size else ec
      else ec
  match ec.back? with
  | some last =>
    ec.set! (ec.size - 1) { last with credits := min (last.credits + credits) (2 ^ 64 - 1) }
  | none => ec

/-- Compare two stored `i64` values. -/
def toI64 (x : Nat) : Int := if x ≥ 2 ^ 63 then (x : Int) - 2 ^ 64 else x

/-- Firedancer `fd_vsv_process_timestamp`: timestamps and their slots never
go backwards, and a slot keeps its timestamp. -/
def processTimestamp (s : VoteState) (slot ts : Nat) : Except InstrError VoteState :=
  if slot < s.lastTimestampSlot || toI64 ts < toI64 s.lastTimestamp
      || (slot == s.lastTimestampSlot && ts != s.lastTimestamp && s.lastTimestampSlot != 0) then
    .error (.custom errTimestampTooOld)
  else .ok { s with lastTimestampSlot := slot, lastTimestamp := ts }

/-- Firedancer `double_lockouts`: a vote's confirmation count grows once
enough newer votes are stacked on it. -/
def doubleLockouts (votes : Array LandedVote) : Array LandedVote :=
  votes.mapIdx fun i v =>
    if votes.size > i + v.confirmations then
      { v with confirmations := min (v.confirmations + 1) (2 ^ 32 - 1) }
    else v

/-- Firedancer `fd_vsv_process_next_vote_slot`: push a vote on the tower.
Votes whose lockout expired before the new slot are dropped; a full tower
roots its oldest vote and earns that vote's credits. -/
def processNextVoteSlot (s : VoteState) (next epoch currentSlot : Nat) : VoteState :=
  if (s.votes.back?.map fun l => decide (next ≤ l.slot)).getD false then s
  else
    let votes := (s.votes.toList.reverse.dropWhile fun v => lastLockedOutSlot v < next).reverse.toArray
    let landed : LandedVote :=
      { latency := voteLatency next currentSlot, slot := next, confirmations := 0 }
    let s : VoteState :=
      if votes.size = maxLockoutHistory then
        { s with votes := votes.extract 1 votes.size
                 rootSlot := votes[0]?.map (·.slot)
                 epochCredits := incrementCredits s.epochCredits epoch (creditsForVote votes 0) }
      else { s with votes }
    { s with votes := doubleLockouts (s.votes.push landed) }

/-- `SlotHashes`: (slot, bank hash) of recent slots of this fork, newest
first. -/
abbrev SlotHashes := Array (Nat × ByteArray)

/-- The walk of Firedancer `check_slots_are_valid`: `i` runs through the
vote slots (oldest first), `j` backwards through the slot hashes. -/
def slotsWalk (lastVoted : Option Nat) (slots : Array Nat) (sh : SlotHashes) :
    Nat → Nat → Nat → Nat × Nat
  | 0, i, j => (i, j)
  | fuel + 1, i, j =>
    if i < slots.size && j > 0 then
      if (lastVoted.map fun l => decide (slots[i]! ≤ l)).getD false then
        slotsWalk lastVoted slots sh fuel (i + 1) j
      else if slots[i]! ≠ (sh[j - 1]!).1 then slotsWalk lastVoted slots sh fuel i (j - 1)
      else slotsWalk lastVoted slots sh fuel (i + 1) (j - 1)
    else (i, j)

/-- Firedancer `process_vote` (the legacy `Vote` instruction): the new slots
must be slots of this fork, and the hash must be that of the newest one. -/
def processVote (s : VoteState) (slots : Array Nat) (hash : ByteArray) (sh : SlotHashes)
    (epoch currentSlot : Nat) : Except InstrError VoteState := do
  if slots.isEmpty then throw (.custom errEmptySlots)
  let earliest := (sh.back?.map (·.1)).getD 0
  let vs := slots.filter (· ≥ earliest)
  if vs.isEmpty then throw (.custom errVotesTooOldAllFiltered)
  let (i, j) := slotsWalk (s.votes.back?.map (·.slot)) vs sh (vs.size + sh.size + 1) 0 sh.size
  if j = sh.size then throw (.custom errVoteTooOld)
  if i ≠ vs.size then throw (.custom errSlotsMismatch)
  if (sh[j]?.map (·.2)) != some hash then throw (.custom errSlotHashMismatch)
  return vs.foldl (fun s x => processNextVoteSlot s x epoch currentSlot) s

/-- Firedancer `fd_vote_contains_slot`: Rust's `binary_search_by` over the
tower, which need not be sorted in a fuzzed account. -/
def containsSlot (votes : Array LandedVote) (slot : Nat) : Bool :=
  if votes.isEmpty then false
  else (votes[go votes.size votes.size 0]?.map (·.slot)) == some slot
where
  go : Nat → Nat → Nat → Nat
    | 0, _, base => base
    | fuel + 1, size, base =>
      if size > 1 then
        let half := size / 2
        let mid := base + half
        go fuel (size - half) (if slot < ((votes[mid]?.map (·.slot)).getD 0) then base else mid)
      else base

/-- The walk of Firedancer `check_and_filter_proposed_vote_state`: every
proposed slot (the root first, if any) must be in the slot hashes, or older
than all of them.  Returns the indexes reached and the proposed lockouts to
drop (too old to check and not already in the tower). -/
def filterWalk (votes lockouts : Array LandedVote) (sh : SlotHashes) :
    Nat → Option Nat → Nat → Nat → Array Nat → Except InstrError (Nat × Nat × Array Nat)
  | 0, _, idx, shIdx, drop => .ok (idx, shIdx, drop)
  | fuel + 1, rootToCheck, idx, shIdx, drop =>
    if idx < lockouts.size && shIdx > 0 then
      let slot := rootToCheck.getD (lockouts[idx]!).slot
      if rootToCheck.isNone && idx > 0 && slot ≤ (lockouts[idx - 1]!).slot then
        .error (.custom errSlotsNotOrdered)
      else
        let ancestor := (sh[shIdx - 1]!).1
        if slot < ancestor then
          if shIdx = sh.size then
            -- Older than the whole history, whose oldest slot is `ancestor`:
            -- cannot be checked. (Firedancer's `proposed_vote_slot >=
            -- earliest_slot_hash_in_history` test here is an assertion.)
            let drop := if !containsSlot votes slot && rootToCheck.isNone then drop.push idx
              else drop
            if rootToCheck.isSome then filterWalk votes lockouts sh fuel none idx shIdx drop
            else filterWalk votes lockouts sh fuel none (idx + 1) shIdx drop
          else if rootToCheck.isSome then .error (.custom errRootOnDifferentFork)
          else .error (.custom errSlotsMismatch)
        else if slot > ancestor then
          filterWalk votes lockouts sh fuel rootToCheck idx (shIdx - 1) drop
        else if rootToCheck.isSome then filterWalk votes lockouts sh fuel none idx shIdx drop
        else filterWalk votes lockouts sh fuel none (idx + 1) (shIdx - 1) drop
    else .ok (idx, shIdx, drop)

/-- Firedancer `check_and_filter_proposed_vote_state`: the proposed tower
with the unverifiable old slots removed, and its root (replaced by the
newest known vote at or below it when it is older than the slot hashes). -/
def checkAndFilter (s : VoteState) (u : TowerUpdate) (sh : SlotHashes) :
    Except InstrError (Array LandedVote × Option Nat) := do
  let some lastProposed := u.lockouts.back? | throw (.custom errEmptySlots)
  if let some lv := s.votes.back? then
    if lastProposed.slot ≤ lv.slot then throw (.custom errVoteTooOld)
  let some (earliest, _) := sh.back? | throw (.custom errSlotsMismatch)
  if lastProposed.slot < earliest then throw (.custom errVoteTooOld)
  let root : Option Nat :=
    match u.root with
    | some r =>
      if r < earliest then
        match s.votes.toList.reverse.find? (·.slot ≤ r) with
        | some v => some v.slot
        | none => s.rootSlot
      else some r
    | none => none
  let (idx, shIdx, drop) ←
    filterWalk s.votes u.lockouts sh (u.lockouts.size + sh.size + 2) root 0 sh.size #[]
  if idx ≠ u.lockouts.size then throw (.custom errSlotsMismatch)
  if (sh[shIdx]?.map (·.2)) != some u.hash then throw (.custom errSlotHashMismatch)
  let kept := (u.lockouts.zipIdx.filter fun (_, i) => !drop.contains i).map (·.1)
  return (kept, root)

/-- The merge walk of `process_new_vote_state`: a vote of the current tower
that the new tower omits must have expired, a vote in both keeps its
latency and may not lose confirmations. -/
def mergeWalk (votes : Array LandedVote) :
    Nat → Nat → Nat → Array LandedVote → Except InstrError (Array LandedVote)
  | 0, _, _, ns => .ok ns
  | fuel + 1, ci, ni, ns =>
    if ci < votes.size && ni < ns.size then
      let c := votes[ci]!
      let n := ns[ni]!
      if c.slot < n.slot then
        if lastLockedOutSlot c ≥ n.slot then .error (.custom errLockoutConflict)
        else mergeWalk votes fuel (ci + 1) ni ns
      else if c.slot = n.slot then
        if n.confirmations < c.confirmations then .error (.custom errConfirmationRollBack)
        else mergeWalk votes fuel (ci + 1) (ni + 1) (ns.set! ni { n with latency := c.latency })
      else mergeWalk votes fuel ci (ni + 1) ns
    else .ok ns

/-- Firedancer `process_new_vote_state`: replace the tower by a proposed
one, after checking that it is well formed and consistent with the current
tower.  Votes at or below the new root earn their credits. -/
def processNewVoteState (s : VoteState) (newState : Array LandedVote) (newRoot : Option Nat)
    (timestamp : Option Nat) (epoch currentSlot : Nat) : Except InstrError VoteState := do
  if newState.size > maxLockoutHistory then throw (.custom errTooManyVotes)
  match newRoot, s.rootSlot with
  | some nr, some r => if nr < r then throw (.custom errRootRollBack)
  | none, some _ => throw (.custom errRootRollBack)
  | _, none => pure ()
  let _ ← newState.foldlM (init := (none : Option LandedVote)) fun prev v => do
    if v.confirmations = 0 then throw (.custom errZeroConfirmations)
    if v.confirmations > maxLockoutHistory then throw (.custom errConfirmationTooLarge)
    if let some nr := newRoot then
      if v.slot ≤ nr && nr ≠ 0 then throw (.custom errSlotSmallerThanRoot)
    if let some p := prev then
      if p.slot ≥ v.slot then throw (.custom errSlotsNotOrdered)
      if p.confirmations ≤ v.confirmations then throw (.custom errConfirmationsNotOrdered)
      if v.slot > lastLockedOutSlot p then throw (.custom errNewVoteStateLockoutMismatch)
    pure (some v)
  -- Votes the new root finalizes.
  let rooted := match newRoot with
    | some nr => (s.votes.toList.takeWhile (·.slot ≤ nr)).length
    | none => 0
  let earned := (List.range rooted).foldl (fun acc i => acc + creditsForVote s.votes i) 0
  let ns ← mergeWalk s.votes (s.votes.size + newState.size + 1) rooted 0 newState
  let ns := ns.map fun v =>
    if v.latency = 0 then { v with latency := voteLatency v.slot currentSlot } else v
  let s := if s.rootSlot ≠ newRoot then
      { s with epochCredits := incrementCredits s.epochCredits epoch earned }
    else s
  let s ← match timestamp, ns.back? with
    | some ts, some last => processTimestamp s last.slot ts
    | _, _ => pure s
  return { s with rootSlot := newRoot, votes := ns }

/-! ## Authorized voters -/

/-- Firedancer `fd_vote_state_v4_get_and_update_authorized_voter`: the voter
for an epoch is the entry of that epoch or else of the latest earlier one,
which is then recorded for the epoch; entries older than the previous epoch
are dropped. -/
def authorizedVoter (s : VoteState) (epoch : Nat) : Except InstrError (Pubkey × VoteState) :=
  let voters := s.authorizedVoters
  let found : Option (Pubkey × List (Nat × Pubkey)) :=
    match voters.find? (·.1 == epoch) with
    | some (_, k) => some (k, voters)
    | none => ((voters.filter (·.1 < epoch)).getLast?).map fun (_, k) =>
        (k, insertVoter voters epoch k)
  match found with
  | none => .error .invalidAccountData
  | some (k, voters) =>
    .ok (k, { s with authorizedVoters := voters.filter fun (e, _) => e ≥ epoch - 1 })

/-- Firedancer `fd_vote_state_v4_set_new_authorized_voter`: schedule a new
voter for `targetEpoch`.  The withdrawer or the current voter must have
signed, and an epoch can be assigned only once. -/
def setNewAuthorizedVoter (s : VoteState) (authorized : Pubkey) (currentEpoch targetEpoch : Nat)
    (withdrawerSigned : Bool) (signers : List Pubkey) : Except InstrError VoteState := do
  let (voter, s) ← authorizedVoter s currentEpoch
  if !withdrawerSigned && !signers.contains voter then throw .missingRequiredSignature
  if s.authorizedVoters.any (·.1 == targetEpoch) then throw (.custom errTooSoonToReauthorize)
  return { s with authorizedVoters := insertVoter s.authorizedVoters targetEpoch authorized }

/-- The voter arms of Firedancer `authorize`: `authorized` becomes the
voter from the epoch after the current leader schedule's.  `keys` are the
keys accepted as signatures. -/
def scheduleVoter (s : VoteState) (authorized : Pubkey) (keys : List Pubkey) (clock : ClockSysvar) :
    Except InstrError VoteState := do
  let target := clock.leaderScheduleEpoch + 1
  if target ≥ 2 ^ 64 then throw .invalidAccountData
  setNewAuthorizedVoter s authorized clock.epoch target (keys.contains s.authorizedWithdrawer) keys

/-! ## The Alpenglow migration -/

/-- The `alpenglow` feature id, which owns the migration's accounts. -/
def alpenglowFeatureId : ByteArray :=
  ByteArray.mk #[0x85, 0xef, 0x0f, 0xe4, 0x19, 0x36, 0x51, 0xb2, 0xce, 0x05, 0xd0, 0x3e, 0x6a, 0xc1,
    0x16, 0x80, 0x53, 0x9b, 0x0a, 0x2e, 0xf6, 0xba, 0xa0, 0xe8, 0x3a, 0x98, 0x02, 0x13, 0x0b, 0xdf,
    0x14, 0x73]

def alpenglowPda (seed : String) : Option ByteArray :=
  (List.range 256).reverse.findSome? fun bump =>
    derivePda alpenglowFeatureId #[seed.toUTF8] (some (UInt8.ofNat bump))

/-- Address of the account holding the Alpenglow genesis certificate
(Firedancer `fd_alpenglow_pda( "carlgration" )`).  Once it exists the chain
has left tower consensus (`fd_alpenglow_migration_slot`) and tower votes
are rejected. -/
def genesisCertificateAddress := alpenglowPda "carlgration"

/-- Firedancer `fd_alpenglow_migration_slot`: the slot stored in the genesis
certificate account, if that account exists. -/
def migrationSlot (account : Pubkey → Option Account) : Option Nat := do
  -- SIMD-0384: the genesis certificate account supplies the migration slot;
  -- activating the feature alone does not supply that evidence.
  let k ← Pubkey.ofBytes? (← genesisCertificateAddress)
  let a ← account k
  if a.lamports ≠ 0 && a.data.size ≥ 8 then some (loadLE a.data 0 8) else none

/-! ## Execution -/

/-- `DEFAULT_COMPUTE_UNITS` of the vote program. -/
def computeUnits : Nat := 2100
/-- Cost of verifying a BLS proof of possession. -/
def proofOfPossessionUnits : Nat := 34500

/-- What the vote program reads besides its accounts. -/
structure Env where
  features : FeatureSet
  sysvars : SysvarCache
  /-- The bank's rent parameters (bincode `Rent`). -/
  bankRent : RentSysvar
  /-- The Alpenglow genesis certificate exists. -/
  alpenglowMigrated : Bool

/-- Accounts and compute units reached before success or failure. -/
structure St where
  txn : TxnCtx
  cu : Nat

abbrev M := ExceptT (Halt InstrError) (StateM St)

private abbrev fail {α} (e : InstrError) : M α := throw (.failed e)

/-- A point the model does not cover. -/
def gap (what : Gap) : M α := throw (.gap what)

def liftE (x : Except InstrError α) : M α :=
  match x with
  | .ok a => pure a
  | .error e => fail e

def charge (n : Nat) : M Unit := do
  let s ← get
  if n > s.cu then
    set { s with cu := 0 }
    fail .computationalBudgetExceeded
  set { s with cu := s.cu - n }

section
variable (instr : InstrInfo) (env : Env)

def upd (f : TxnCtx → Except InstrError TxnCtx) : M Unit := do
  match f (← get).txn with
  | .ok t => modify fun s => { s with txn := t }
  | .error e => fail e

def keyAt (i : Nat) : M Pubkey := do
  let some ia := instr.accounts[i]? | fail .missingAccount
  let some k := (← get).txn.keys[ia.indexInTxn]? | fail .missingAccount
  return k

def acctAt (i : Nat) : M Account := do
  let some (_, a) := (← get).txn.instrAcct? instr i | fail .missingAccount
  return a

def requireAccts (n : Nat) : M Unit := do
  if instr.accounts.size < n then fail .missingAccount

/-- Firedancer `fd_sysvar_instr_acct_check`: account `i` is the sysvar. -/
def requireSysvarAcct (i : Nat) (k : Pubkey) : M Unit := do
  if (← keyAt instr i) ≠ k then fail .invalidArgument

def sysvar {α : Type} (v : Option α) : M α :=
  match v with
  | some d => pure d
  | none => fail .unsupportedSysvar

/-- Keys of the instruction's signer accounts (Firedancer
`fd_exec_instr_ctx_get_signers`). -/
def signers : M (List Pubkey) := do
  let t := (← get).txn
  return instr.accounts.toList.filterMap fun ia =>
    if ia.isSigner then t.keys[ia.indexInTxn]? else none

def requireSigned (keys : List Pubkey) (k : Pubkey) : M Unit := do
  if !keys.contains k then fail .missingRequiredSignature

/-- Firedancer `get_vote_state_handler_checked`: the vote account's state,
converted to V4. -/
def loadState : M VoteState := do
  let key ← keyAt instr 0
  match decode key (← acctAt instr 0).data with
  | none | some .uninitialized => fail .invalidAccountData
  | some .v5 => gap .voteV5
  | some (.legacy s) =>
    if s.authorizedVoters.isEmpty then fail .uninitializedAccount else pure s
  | some (.current s) => pure s

/-- Firedancer `fd_vote_state_v4_set_vote_account_state`: write the state
over the start of the account data.  An account of an older, smaller
layout is first grown to the V4 size, which it must be able to pay rent
for. -/
def storeState (s : VoteState) : M Unit := do
  let a ← acctAt instr 0
  if a.data.size < stateV4Size then
    if rentExemptMinimum env.bankRent stateV4Size ≤ a.lamports then
      match (← get).txn.setDataLength instr 0 stateV4Size with
      | .ok t => modify fun st => { st with txn := t }
      | .error _ => fail .accountNotRentExempt
    else fail .accountNotRentExempt
  upd (·.writeDataAt instr 0 0 s.encode)

/-- Firedancer `authorize`.  `keys` are the keys accepted as signatures:
the instruction's signers, or the derived key of the seeded variants. -/
def authorize (authorized : Pubkey) (kind : Authorize) (keys : List Pubkey) (clock : ClockSysvar) :
    M Unit := do
  let s ← loadState instr
  match kind with
  | .voter =>
    -- With a BLS key registered, the voter can only change together with it.
    if s.blsPubkey.isSome then fail .invalidInstructionData
    storeState instr env (← liftE (scheduleVoter s authorized keys clock))
  | .withdrawer =>
    requireSigned keys s.authorizedWithdrawer
    storeState instr env { s with authorizedWithdrawer := authorized }
  | .voterWithBls blsKey proof =>
    -- SIMD-0387: the new voter's BLS key comes with a proof of possession bound to
    -- this vote account.
    charge proofOfPossessionUnits
    let key ← keyAt instr 0
    if !Crypto.Bls12381.proofOfPossessionVerify ("ALPENGLOW".toUTF8 ++ key.bytes ++ blsKey) proof blsKey then
      fail .invalidArgument
    let s ← liftE (scheduleVoter s authorized keys clock)
    storeState instr env { s with blsPubkey := some blsKey }

/-- Firedancer `process_authorize_with_seed_instruction`: the current
authority is an address derived from account 2, which must have signed. -/
def authorizeWithSeed (authorized : Pubkey) (kind : Authorize) (owner : Pubkey)
    (seed : ByteArray) : M Unit := do
  requireSysvarAcct instr 1 Pubkey.sysvarClock
  let clock ← sysvar env.sysvars.clock
  let keys ← if TxnCtx.isSignerIdx instr 2 then do
      let base ← keyAt instr 2
      pure [← liftE (System.addressWithSeed base seed owner)]
    else pure []
  authorize instr env authorized kind keys clock

def requireSignerAcct (i : Nat) : M Unit := do
  if !TxnCtx.isSignerIdx instr i then fail .missingRequiredSignature

/-- The slot hashes and clock every vote needs, and the state with the
epoch's voter checked against the signers. -/
def beginVote : M (SlotHashes × ClockSysvar × VoteState) := do
  let sh ← sysvar env.sysvars.slotHashes
  let clock ← sysvar env.sysvars.clock
  let s ← loadState instr
  let (voter, s) ← liftE (authorizedVoter s clock.epoch)
  requireSigned (← signers instr) voter
  return (sh.entries, clock, s)

/-- Firedancer `process_vote_state_update` / `process_tower_sync`. -/
def updateTower (u : TowerUpdate) : M Unit := do
  let (sh, clock, s) ← beginVote instr env
  let (lockouts, root) ← liftE (checkAndFilter s u sh)
  let s ← liftE (processNewVoteState s lockouts root u.timestamp clock.epoch clock.slot)
  storeState instr env s

/-- Firedancer `withdraw`: take lamports out of the vote account.  Emptying
it closes it, which is refused for an account that earned credits in this
or the previous epoch; otherwise it must stay rent exempt. -/
def withdraw (lamports : Nat) : M Unit := do
  requireAccts instr 2
  let rent ← sysvar env.sysvars.rent
  let clock ← sysvar env.sysvars.clock
  let s ← loadState instr
  requireSigned (← signers instr) s.authorizedWithdrawer
  let a ← acctAt instr 0
  if lamports > a.lamports then fail .insufficientFunds
  let remaining := a.lamports - lamports
  if remaining = 0 then
    if s.pendingDelegatorRewards > 0 then fail .insufficientFunds
    let active := (s.epochCredits.back?.map fun c => decide (clock.epoch - c.epoch < 2)).getD false
    if active then fail (.custom errActiveVoteAccountClose)
    -- Deinitialize: zero the whole account.
    upd (·.writeDataAt instr 0 0 (ByteArray.mk (Array.replicate a.data.size 0)))
  else
    let minBalance := rentExemptMinimum rent a.data.size + s.pendingDelegatorRewards
    if minBalance ≥ 2 ^ 64 then fail .arithmeticOverflow
    if remaining < minBalance then fail .insufficientFunds
  upd fun t => t.setLamports instr 0 (a.lamports - lamports)
  let dst ← acctAt instr 1
  if dst.lamports + lamports ≥ 2 ^ 64 then fail .arithmeticOverflow
  upd fun t => t.setLamports instr 1 (dst.lamports + lamports)

/-- SIMD-0138: tower votes other than `TowerSync` are refused once
`deprecate_legacy_vote_ixs` is active or the chain migrated to Alpenglow. -/
def rejectLegacyVotes : Bool :=
  env.features.active .deprecate_legacy_vote_ixs || env.alpenglowMigrated

/-- Firedancer `fd_vote_program_execute`. -/
def process : M Unit := do
  charge computeUnits
  let me ← acctAt instr 0
  if me.owner ≠ Pubkey.voteProgram then fail .invalidAccountOwner
  let some ix := decodeInstr instr.data | fail .invalidInstructionData
  match ix with
  | .initializeAccount node voter withdrawer commission =>
    requireSysvarAcct instr 1 Pubkey.sysvarRent
    let rent ← sysvar env.sysvars.rent
    if me.lamports < rentExemptMinimum rent me.data.size then fail .insufficientFunds
    requireSysvarAcct instr 2 Pubkey.sysvarClock
    let clock ← sysvar env.sysvars.clock
    if me.data.size ≠ stateV4Size then fail .invalidAccountData
    let key ← keyAt instr 0
    match decode key me.data with
    | none => fail .invalidAccountData
    | some .uninitialized => pure ()
    | some (.legacy s) =>
      if !s.authorizedVoters.isEmpty then fail .accountAlreadyInitialized
    | some (.current _) | some .v5 => fail .accountAlreadyInitialized
    requireSigned (← signers instr) node
    storeState instr env
      { nodePubkey := node, authorizedWithdrawer := withdrawer
        inflationRewardsCollector := key, blockRevenueCollector := node
        inflationRewardsCommissionBps := commission * 100
        blockRevenueCommissionBps := defaultBlockRevenueCommissionBps
        authorizedVoters := [(clock.epoch, voter)] }
  | .authorize key kind =>
    requireSysvarAcct instr 1 Pubkey.sysvarClock
    let clock ← sysvar env.sysvars.clock
    authorize instr env key kind (← signers instr) clock
  | .authorizeWithSeed kind owner seed newAuthority =>
    requireAccts instr 3
    authorizeWithSeed instr env newAuthority kind owner seed
  | .authorizeCheckedWithSeed kind owner seed =>
    requireAccts instr 4
    let newAuthority ← keyAt instr 3
    requireSignerAcct instr 3
    authorizeWithSeed instr env newAuthority kind owner seed
  | .updateValidatorIdentity =>
    requireAccts instr 2
    let node ← keyAt instr 1
    let s ← loadState instr
    let keys ← signers instr
    requireSigned keys s.authorizedWithdrawer
    requireSigned keys node
    -- Before SIMD-0232 the block revenue collector follows the node.
    let s := { s with nodePubkey := node }
    let s := if env.features.active .custom_commission_collector then s
      else { s with blockRevenueCollector := node }
    storeState instr env s
  | .updateCommission commission =>
    -- SIMD-0079 exempted decreases from the half-epoch restriction.
    -- SIMD-0249 supersedes the timing restriction: store the change now;
    -- reward calculation selects the earlier epoch's commission.
    let _ ← sysvar env.sysvars.epochSchedule
    let _ ← sysvar env.sysvars.clock
    let s ← loadState instr
    requireSigned (← signers instr) s.authorizedWithdrawer
    storeState instr env { s with inflationRewardsCommissionBps := commission * 100 }
  | .vote slots hash timestamp =>
    if rejectLegacyVotes env then fail .invalidInstructionData
    requireSysvarAcct instr 1 Pubkey.sysvarSlotHashes
    let _ ← sysvar env.sysvars.slotHashes
    requireSysvarAcct instr 2 Pubkey.sysvarClock
    let (sh, clock, s) ← beginVote instr env
    let s ← liftE (processVote s slots hash sh clock.epoch clock.slot)
    let s ← match timestamp with
      | some ts => liftE (processTimestamp s (slots.foldl max 0) ts)
      | none => pure s
    storeState instr env s
  | .updateVoteState u =>
    if rejectLegacyVotes env then fail .invalidInstructionData
    updateTower instr env u
  | .towerSync u =>
    if env.alpenglowMigrated then fail .invalidInstructionData
    updateTower instr env u
  | .withdraw lamports => withdraw instr env lamports
  | .authorizeChecked kind =>
    requireAccts instr 4
    let voter ← keyAt instr 3
    requireSignerAcct instr 3
    requireSysvarAcct instr 1 Pubkey.sysvarClock
    let clock ← sysvar env.sysvars.clock
    authorize instr env voter kind (← signers instr) clock
  | .initializeAccountV2 => fail .invalidInstructionData
  | .updateCommissionBps bps kind =>
    -- SIMD-0291 takes basis points directly; the legacy instruction above takes percent.
    if kind = .blockRevenue && !env.features.active .block_revenue_sharing then
      fail .invalidInstructionData
    let s ← loadState instr
    requireSigned (← signers instr) s.authorizedWithdrawer
    storeState instr env <| match kind with
      | .inflationRewards => { s with inflationRewardsCommissionBps := bps }
      | .blockRevenue => { s with blockRevenueCommissionBps := bps }
  | .updateCommissionCollector kind =>
    -- SIMD-0232: choose the collector for this revenue stream independently.
    if !env.features.active .custom_commission_collector then fail .invalidInstructionData
    requireAccts instr 3
    let collectorKey ← keyAt instr 1
    let key ← keyAt instr 0
    let rent ← sysvar env.sysvars.rent
    let s ← loadState instr
    requireSigned (← signers instr) s.authorizedWithdrawer
    -- A collector other than the vote account must be a rent exempt,
    -- writable system account.
    if collectorKey ≠ key then
      let c ← acctAt instr 1
      if c.owner ≠ Pubkey.systemProgram then fail .invalidAccountOwner
      if c.lamports < rentExemptMinimum rent c.data.size then fail .insufficientFunds
      if !TxnCtx.isWritableIdx instr 1 then fail .invalidArgument
    storeState instr env <| match kind with
      | .inflationRewards => { s with inflationRewardsCollector := collectorKey }
      | .blockRevenue => { s with blockRevenueCollector := collectorKey }
  | .depositDelegatorRewards => fail .invalidInstructionData
  | .updateLocation =>
    if !env.features.active .validator_location_registration then fail .invalidInstructionData
    gap .voteUpdateLocation

end

end Svm.Vote
