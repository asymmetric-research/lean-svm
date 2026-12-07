import Svm.Proof.Codec
import Svm.Proof.Local
import Svm.Spec.Program.VoteState

/-!
# The vote state as bytes

`decode_eq` and `encode_eq` restate the codec-built decoder and V4 encoder
as they were written out by hand before codecs (`Hand`).
-/

namespace Svm.Vote

open Bincode Codec
open Bytes (le)

namespace Layout

theorem landedVote_enc (v : LandedVote) :
    landedVote.enc v = le 1 v.latency ++ le 8 v.slot ++ le 4 v.confirmations := by
  simp only [landedVote, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc,
    ByteArray.append_empty, ByteArray.append_assoc]
  rfl

theorem epochCredits_enc (c : EpochCredits) :
    epochCredits.enc c = le 8 c.epoch ++ le 8 c.credits ++ le 8 c.prevCredits := by
  simp only [epochCredits, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc,
    ByteArray.append_empty, ByteArray.append_assoc]
  rfl

theorem voters_enc (l : List (Nat × Pubkey)) :
    voters.enc l = le 8 l.length ++ (l.map fun (e, k) => le 8 e ++ k.bytes).foldl (· ++ ·) ByteArray.empty := by
  show (vec maxAuthorizedVoters (u64.prod key)).enc l.toArray = _
  rw [vec_enc, List.foldl_toArray, List.size_toArray, List.foldl_map]
  rfl

theorem option_enc (c : Codec α) (o : Option α) :
    (option c).enc o = match o with | some x => le 1 1 ++ c.enc x | none => le 1 0 := by
  cases o with
  | none => exact optional_enc_none _ _
  | some x => rfl

/-- A vector's bytes: the length, then each value, as the hand-written encoder put them. -/
theorem vec_enc_list (max : Nat) (c : Codec α) (xs : Array α) :
    (vec max c).enc xs = le 8 xs.size ++ (xs.toList.map c.enc).foldl (· ++ ·) ByteArray.empty := by
  rw [vec_enc, List.foldl_map, Array.foldl_toList]

end Layout

theorem encode_eq (s : VoteState) : s.encode =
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
      ++ le 8 s.lastTimestampSlot ++ le 8 s.lastTimestamp := by
  have hv : Layout.landedVote.enc = fun v => le 1 v.latency ++ le 8 v.slot ++ le 4 v.confirmations :=
    funext Layout.landedVote_enc
  have hc : Layout.epochCredits.enc = fun c => le 8 c.epoch ++ le 8 c.credits ++ le 8 c.prevCredits :=
    funext Layout.epochCredits_enc
  simp only [VoteState.encode, Layout.v4, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc,
    Layout.vec_enc_list, Layout.voters_enc, Layout.option_enc, hv, hc, ByteArray.append_empty]
  cases s.blsPubkey <;> cases s.rootSlot <;> simp only [ByteArray.append_assoc] <;> rfl

/-! The decoder as it was written out by hand before codecs. -/
namespace Hand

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

def tail (bare priorVoters : Bool) (r : Rd) :
    Option (Array LandedVote × Option Nat × List (Nat × Pubkey) × Array EpochCredits × Nat × Nat) := do
  let (votes, r) ← Rd.vec maxLockoutHistory (landedVote bare) r
  let (rootSlot, r) ← r.optU64
  let (voters, r) ← Rd.vec maxAuthorizedVoters voter r
  let r ← if priorVoters then do
      let (_, r) ← r.take (32 * 48 + 8)
      let (_, r) ← r.flag
      pure r
    else pure r
  let (credits, r) ← Rd.vec maxEpochCreditsHistory epochCredits r
  let (tsSlot, r) ← r.u64
  let (ts, _) ← r.u64
  return (votes, rootSlot, voters.foldl (fun m (e, k) => insertVoter m e k) [], credits, tsSlot, ts)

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
      tail (kind == 1) true r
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
      tail false false r
    return .current
      { nodePubkey := node, authorizedWithdrawer := withdrawer
        inflationRewardsCollector := irc, blockRevenueCollector := brc
        inflationRewardsCommissionBps := irBps, blockRevenueCommissionBps := brBps
        pendingDelegatorRewards := pending, blsPubkey := bls
        votes, rootSlot, authorizedVoters, epochCredits, lastTimestampSlot, lastTimestamp }
  | 4 => if d.size = stateV5Size then return .v5 else none
  | _ => none

end Hand

namespace Layout

theorem landedVote_dec : landedVote.dec = Hand.landedVote false := rfl
theorem lockout_dec : lockout.dec = Hand.landedVote true := rfl
theorem voter_dec : (u64.prod key).dec = Hand.voter := rfl
theorem epochCredits_dec : epochCredits.dec = Hand.epochCredits := rfl

theorem bls_dec (r : Rd) : (option (bytes blsPubkeySize)).dec r =
    (Rd.flag r).bind fun w => if w.1 then (w.2.take blsPubkeySize).map fun x => (some x.1, x.2) else some (none, w.2) := by
  obtain ⟨b, pos⟩ := r
  rw [option_dec, show Rd.flag { b, pos } = bool.dec { b, pos } from rfl, bool_dec]
  by_cases h : b.size < pos + 1
  · simp [h]
  · simp only [h, ite_false]
    rcases (b.get! pos).toNat with _ | _ | t
    · simp
    · simp only [show ¬ (0 + 1 > 1) by omega, ite_false, Option.bind_some,
        show (0 + 1 == 1) = true from rfl, ite_true]
      rw [show (bytes blsPubkeySize).dec { b, pos := pos + 1 } = Rd.take { b, pos := pos + 1 } blsPubkeySize from rfl]
      cases Rd.take { b, pos := pos + 1 } blsPubkeySize <;> rfl
    · simp

theorem priorVoters_dec (r : Rd) : priorVoters.dec r =
    ((r.take (32 * 48 + 8)).bind fun w => (Rd.flag w.2).bind fun w' => some ((), w'.2)) := by
  rw [priorVoters, map_dec, prod_dec, skip_dec_take]
  cases r.take (32 * 48 + 8) with
  | none => rfl
  | some w =>
    simp only [Option.map_some, Option.bind_some, show bool.dec = Rd.flag from rfl]
    cases Rd.flag w.2 <;> rfl

end Layout

private theorem ite_map (c : Prop) [Decidable c] (a b : Option α) (f : α → β) :
    (if c then a else b).map f = if c then a.map f else b.map f := by
  split <;> rfl

theorem decode_eq (vk : Pubkey) (d : ByteArray) : decode vk d = Hand.decode vk d := by
  simp only [decode, Hand.decode, Read.bind_apply]
  rw [show Codec.u32.dec { b := d } = Rd.u32 { b := d } from rfl]
  cases Rd.u32 ({ b := d } : Rd) with
  | none => rfl
  | some w =>
    obtain ⟨kind, r⟩ := w
    simp only [Option.bind_eq_bind, Option.bind_some]
    match kind with
    | 0 => rfl
    | 1 | 2 | 3 =>
      simp only [Read.bind_apply, Read.pure_apply, Layout.legacy, Layout.v4, record_dec, Fields.bind_dec,
        Fields.field_dec, Fields.pure_dec, Hand.tail, Layout.voters, map_dec, vec_dec, Layout.lockout_dec,
        Layout.landedVote_dec, Layout.epochCredits_dec, Layout.voter_dec, option_u64_dec, Layout.bls_dec,
        Layout.priorVoters_dec, key_dec_eq, u64_dec, show u8.dec = Rd.u8 from rfl, show u16.dec = Rd.u16 from rfl,
        Option.bind_eq_bind, Option.bind_assoc, Option.bind_map, Option.map_bind, ite_true, ite_false,
        show ((1 : Nat) == 1) = true from rfl, show ((2 : Nat) == 1) = false from rfl, Bool.false_eq_true]
      simp only [Function.comp_def, Option.map_bind, ite_map, Option.map_some, Option.bind_some,
        Option.pure_def, Option.bind_assoc, Layout.Legacy.toV4, Option.ite_bind, Option.bind_map]
    | 4 => split <;> rfl
    | k + 5 => rfl

/-! ## The pending delegator rewards in place

Reward sweeps and fee deposits read and write the pending delegator rewards
at a byte offset without decoding the account.  For an account that decodes,
the offset is the codec's `pendingDelegatorRewards` field. -/

theorem v4PendingRewardsOffset_some {d : ByteArray} {off : Nat} (h : v4PendingRewardsOffset d = some off) :
    off = 136 ∧ d.size = stateV4Size ∧ loadLE d 0 4 = 3 := by
  unfold v4PendingRewardsOffset at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    cases h
    exact ⟨rfl, c.1, c.2⟩
  · cases h

/-- A V4 account decodes as the V4 layout after its tag. -/
theorem decode_v4 (vk : Pubkey) {d : ByteArray} (hs : 4 ≤ d.size) (ht : loadLE d 0 4 = 3) :
    decode vk d = (Layout.v4.dec { b := d, pos := 4 }).map fun w => .current w.1 := by
  simp only [decode, Read.bind_apply]
  rw [show Codec.u32.dec { b := d } = (uint 4).dec { b := d, pos := 0 } from rfl, uint_dec]
  simp only [show ¬ d.size < 0 + 4 by omega, ite_false, ht, Option.bind_some, Nat.zero_add,
    Read.bind_apply, Read.pure_apply]
  cases Layout.v4.dec { b := d, pos := 4 } <;> rfl

/-- The bytes at the V4 offset hold the decoded pending rewards, and writing
them changes the pending rewards and nothing else that the codec reads, even
though the votes, voters and credits after them have variable lengths. -/
theorem v4PendingRewards {vk : Pubkey} {d : ByteArray} {s : VoteState} {off : Nat}
    (hd : decode vk d = some (.current s)) (ho : v4PendingRewardsOffset d = some off) (x : Nat) :
    loadLE d off 8 = s.pendingDelegatorRewards ∧
    decode vk (storeLE d off x 8) = some (.current { s with pendingDelegatorRewards := x % 2 ^ 64 }) := by
  obtain ⟨rfl, hs, ht⟩ := v4PendingRewardsOffset_some ho
  rw [decode_v4 vk (by rw [hs]; decide) ht] at hd
  rw [decode_v4 vk (by rw [storeLE_size, hs]; decide) (by rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega), ht])]
  obtain ⟨⟨s', r⟩, hv, he⟩ := Option.map_eq_some_iff.mp hd
  simp only [Versioned.current.injEq] at he
  subst he
  have hsz : d.size = 3762 := hs
  have hsz' : (storeLE d 136 x 8).size = 3762 := by rw [storeLE_size, hsz]
  -- The fields before the pending rewards have fixed widths.
  simp only [Layout.v4, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, key_dec_at,
    show u16 = uint 2 from rfl, show u64 = uint 8 from rfl, uint_dec, hsz, hsz', Nat.reduceAdd, Nat.reduceLT,
    ↓reduceIte, Option.bind_some] at hv ⊢
  have hkey : ∀ p, p + 32 ≤ 136 → keyAt (storeLE d 136 x 8) p = keyAt d p := fun p hp => by
    simp only [keyAt, extract_storeLE_disjoint _ _ _ _ _ _ (Or.inl hp)]
  have hload : ∀ p n, p + n ≤ 136 → loadLE (storeLE d 136 x 8) p n = loadLE d p n := fun p n hp =>
    loadLE_storeLE_disjoint _ _ _ _ _ _ (Or.inl hp)
  rw [hkey 4 (by decide), hkey 36 (by decide), hkey 68 (by decide), hkey 100 (by decide), hload 132 2 (by decide),
    hload 134 2 (by decide), loadLE_storeLE _ _ _ _ (by rw [hsz]; decide), show (256 : Nat) ^ 8 = 2 ^ 64 from rfl]
  -- The fields after them read the same, since only bytes before them changed.
  rw [Local.bind_eq (option_local (bytes_local _)) ?hg (SameFrom.storeLE d x (show 136 + 8 ≤ 144 by decide))]
  · simp only [Option.bind_eq_some_iff] at hv
    obtain ⟨w7, e7, w8, e8, w9, e9, w10, e10, w11, e11, w12, e12, w13, e13, he⟩ := hv
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [e7, e8, e9, e10, e11, e12, e13, Option.bind_some, Option.map_some]
    exact ⟨trivial, trivial⟩
  · unfold Layout.landedVote Layout.voters Layout.epochCredits
    codec_local

/-- Fee deposits find the pending rewards of a V4 account where reward sweeps do. -/
theorem pendingDelegatorRewardsOffset_current {vk : Pubkey} {d : ByteArray} {s : VoteState} {off : Nat}
    (hd : decode vk d = some (.current s)) (ho : pendingDelegatorRewardsOffset d = some off) :
    v4PendingRewardsOffset d = some off := by
  unfold pendingDelegatorRewardsOffset at ho
  split at ho
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    have v5 : decode vk d = some .v5 := by
      simp only [decode, Read.bind_apply]
      rw [show Codec.u32.dec { b := d } = (uint 4).dec { b := d, pos := 0 } from rfl, uint_dec]
      simp [c.1, c.2, stateV5Size]
    rw [v5] at hd
    cases hd
  · exact ho

/-- `v4PendingRewards` at the offset that fee deposits use. -/
theorem pendingDelegatorRewards {vk : Pubkey} {d : ByteArray} {s : VoteState} {off : Nat}
    (hd : decode vk d = some (.current s)) (ho : pendingDelegatorRewardsOffset d = some off) (x : Nat) :
    loadLE d off 8 = s.pendingDelegatorRewards ∧
    decode vk (storeLE d off x 8) = some (.current { s with pendingDelegatorRewards := x % 2 ^ 64 }) :=
  v4PendingRewards hd (pendingDelegatorRewardsOffset_current hd ho) x

end Svm.Vote
