import Svm.Proof.Lib.Sysvars
import Svm.Proof.EpochRewardsSysvar
import Svm.Spec.Block

/-!
# The sysvar cache serves encodings

`SysvarCache.byId` returns the bytes each sysvar was restored from.  Every
sysvar it serves decodes only from canonical bytes, so those bytes are the
encoding of the cached value: `byId_eq` restates `byId` as re-encoding, which
is how it was first written.  `Coherent` holds for the empty cache and is kept
by `restoreOne`, so it holds for every cache the spec builds.
-/

namespace Svm

/-- The value and the bytes of a restored sysvar. -/
theorem Restored.of_some {decode : ByteArray → Option α} {size : Nat} {data : ByteArray} {e : Restored α}
    (h : Restored.of decode size data = some e) : decode e.data = some e.value ∧ e.data = data.extract 0 size := by
  simp only [Restored.of, Option.map_eq_some_iff] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨hv, rfl⟩

/-- Restored bytes already have the sysvar's size. -/
theorem Restored.extract_data {decode : ByteArray → Option α} {size : Nat} {data : ByteArray} {e : Restored α}
    (h : Restored.of decode size data = some e) : e.data.extract 0 size = e.data := by
  rw [(Restored.of_some h).2, ByteArray.extract_extract]
  simp

namespace SysvarCache

/-- Each sysvar `byId` serves holds the encoding of its value. -/
structure Coherent (c : SysvarCache) : Prop where
  clock : ∀ e ∈ c.clockEntry, e.value.encode = e.data
  epochSchedule : ∀ e ∈ c.epochScheduleEntry, e.value.encode = e.data
  epochRewards : ∀ e ∈ c.epochRewardsEntry, e.value.encode = e.data
  rent : ∀ e ∈ c.rentEntry, e.value.encode = e.data
  slotHashes : ∀ e ∈ c.slotHashesEntry, e.value.encode = e.data
  stakeHistory : ∀ e ∈ c.stakeHistoryEntry, e.value.encode = e.data
  lastRestartSlot : ∀ e ∈ c.lastRestartSlotEntry, e.value.encode = e.data

theorem coherent_empty : ({} : SysvarCache).Coherent := by
  constructor <;> simp

theorem restoreOne_coherent {c : SysvarCache} (h : c.Coherent) (addr : Pubkey) (lamports : Nat)
    (data : ByteArray) : (c.restoreOne addr lamports data).Coherent := by
  unfold restoreOne
  repeat' split
  all_goals first
    | exact h
    | refine { h with clock := fun e he => ?_ }
      have he : Restored.of _ _ _ = some e := he
      rw [ClockSysvar.encode_of_decode (Restored.of_some he).1, Restored.extract_data he]
    | refine { h with epochSchedule := fun e he => ?_ }
      have he : Restored.of _ _ _ = some e := he
      rw [EpochSchedule.encode_of_decode (Restored.of_some he).1, Restored.extract_data he]
    | refine { h with epochRewards := fun e he => ?_ }
      have he : Restored.of _ _ _ = some e := he
      rw [EpochRewardsSysvar.encode_of_decode (Restored.of_some he).1,
        show (81 : Nat) = EpochRewardsSysvar.byteSize from rfl, Restored.extract_data he]
    | refine { h with rent := fun e he => ?_ }
      have he : Restored.of _ _ _ = some e := he
      rw [RentSysvar.encode_of_decode (Restored.of_some he).1, Restored.extract_data he]
    | refine { h with slotHashes := fun e he => ?_ }
      have he : Restored.of _ _ _ = some e := he
      exact SlotHashesSysvar.encode_of_decode (Restored.of_some he).1
    | refine { h with stakeHistory := fun e he => ?_ }
      have he : Restored.of _ _ _ = some e := he
      exact StakeHistory.encode_of_decode (Restored.of_some he).1
    | refine { h with lastRestartSlot := fun e he => ?_ }
      have he : Restored.of _ _ _ = some e := he
      exact LastRestartSlot.encode_of_decode (Restored.of_some he).1
    | exact { h with }

/-- Served bytes of an entry whose bytes are its value's encoding. -/
private theorem map_data {enc : α → ByteArray} {o : Option (Restored α)} (h : ∀ e ∈ o, enc e.value = e.data) :
    o.map (·.data) = (o.map (·.value)).map enc := by
  cases o with
  | none => rfl
  | some e => simp [h e rfl]

/-- `byId` as it was first written: the encoding of the cached sysvar. -/
theorem byId_eq {c : SysvarCache} (h : c.Coherent) (id : ByteArray) : c.byId id =
    if id = Pubkey.sysvarClock.bytes then c.clock.map ClockSysvar.encode
    else if id = Pubkey.sysvarEpochSchedule.bytes then c.epochSchedule.map EpochSchedule.encode
    else if id = Pubkey.sysvarEpochRewards.bytes then c.epochRewards.map EpochRewardsSysvar.encode
    else if id = Pubkey.sysvarRent.bytes then c.rent.map RentSysvar.encode
    else if id = Pubkey.sysvarSlotHashes.bytes then c.slotHashes.map SlotHashesSysvar.encode
    else if id = Pubkey.sysvarStakeHistory.bytes then c.stakeHistory.map StakeHistory.encode
    else if id = Pubkey.sysvarLastRestartSlot.bytes then c.lastRestartSlot.map LastRestartSlot.encode
    else none := by
  simp only [byId, clock, epochSchedule, epochRewards, rent, slotHashes, stakeHistory, lastRestartSlot,
    map_data h.clock, map_data h.epochSchedule, map_data h.epochRewards, map_data h.rent, map_data h.slotHashes,
    map_data h.stakeHistory, map_data h.lastRestartSlot]

end SysvarCache

/-- The cache every transaction sees. -/
theorem SlotBank.sysvars_coherent (b : SlotBank) : b.sysvars.Coherent := by
  unfold SlotBank.sysvars
  generalize ([Pubkey.sysvarClock, Pubkey.sysvarEpochRewards, Pubkey.sysvarEpochSchedule,
    Pubkey.sysvarLastRestartSlot, Pubkey.sysvarRecentBlockhashes, Pubkey.sysvarRent,
    Pubkey.sysvarSlotHashes, Pubkey.sysvarStakeHistory] : List Pubkey) = keys
  suffices ∀ c : SysvarCache, c.Coherent → (keys.foldl (fun c k => match b.account k with
      | some a => c.restoreOne k a.lamports a.data
      | none => c) c).Coherent from this {} SysvarCache.coherent_empty
  induction keys with
  | nil => exact fun _ h => h
  | cons k ks ih =>
    intro c h
    simp only [List.foldl_cons]
    apply ih
    split
    · exact SysvarCache.restoreOne_coherent h _ _ _
    · exact h

end Svm
