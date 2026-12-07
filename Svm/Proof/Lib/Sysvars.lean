import Svm.Proof.Codec
import Svm.Spec.Runtime.SysvarTypes
import Svm.Spec.EpochSchedule
import Svm.Spec.Runtime.EpochInflationAccount
import Svm.Spec.Runtime.SlotHistory

/-!
# Sysvar layouts

The codec-built sysvar decoders and encoders, restated as they were written
by hand before codecs: fields at fixed offsets, counted arrays read in
place.  `decodeAt` and `encodeWith` are those hand-written forms of the
counted sysvars.
-/

namespace Svm

open Bincode Codec
open Bytes (le)

theorem ClockSysvar.codec_fixed : ClockSysvar.codec.Fixed 40 fun b pos =>
    ⟨loadLE b pos 8, (UInt64.ofNat (loadLE b (pos + 8) 8)).toInt64, loadLE b (pos + 16) 8,
      loadLE b (pos + 24) 8, (UInt64.ofNat (loadLE b (pos + 32) 8)).toInt64⟩ :=
  record_fixed (Fields.bind_fixed (Fields.field_fixed (uint_fixed 8)) fun _ =>
    Fields.bind_fixed (Fields.field_fixed (map_fixed (uint_fixed 8))) fun _ =>
    Fields.bind_fixed (Fields.field_fixed (uint_fixed 8)) fun _ =>
    Fields.bind_fixed (Fields.field_fixed (uint_fixed 8)) fun _ =>
    Fields.bind_fixed (Fields.field_fixed (map_fixed (uint_fixed 8))) fun _ => Fields.pure_fixed _)

theorem ClockSysvar.decode_eq (b : ByteArray) : ClockSysvar.decode b = (do
    guard (b.size ≥ ClockSysvar.byteSize)
    return ⟨loadLE b 0 8, (loadLE64 b 8 8).toInt64, loadLE b 16 8, loadLE b 24 8, (loadLE64 b 32 8).toInt64⟩ :
      Option ClockSysvar) := by
  rw [ClockSysvar.decode, Fixed.decode_eq ClockSysvar.codec_fixed]
  by_cases h : b.size < 40
  · simp [h, ClockSysvar.byteSize, guard, failure, show ¬ 40 ≤ b.size by omega]
  · simp [h, ClockSysvar.byteSize, guard, loadLE64, Nat.not_lt.mp h]

theorem ClockSysvar.encode_eq (s : ClockSysvar) : s.encode =
    le 8 s.slot ++ le 8 s.epochStartTimestamp.toUInt64.toNat ++ le 8 s.epoch ++
      le 8 s.leaderScheduleEpoch ++ le 8 s.unixTimestamp.toUInt64.toNat := by
  simp only [ClockSysvar.encode, ClockSysvar.codec, record_enc, Fields.bind_enc, Fields.field_enc,
    Fields.pure_enc, i64, map_enc, ByteArray.append_empty, ByteArray.append_assoc]
  rfl

theorem RentSysvar.codec_fixed : RentSysvar.codec.Fixed 17 fun b pos =>
    ⟨loadLE b pos 8, loadLE b (pos + 8) 8, b.get! (pos + 16)⟩ :=
  record_fixed (Fields.bind_fixed (Fields.field_fixed (uint_fixed 8)) fun _ =>
    Fields.bind_fixed (Fields.field_fixed (uint_fixed 8)) fun _ =>
    Fields.bind_fixed (Fields.field_fixed byte_fixed) fun _ => Fields.pure_fixed _)

theorem RentSysvar.decode_eq (b : ByteArray) : RentSysvar.decode b = (do
    guard (b.size ≥ RentSysvar.byteSize)
    return ⟨loadLE b 0 8, loadLE b 8 8, b.get! 16⟩ : Option RentSysvar) := by
  rw [RentSysvar.decode, Fixed.decode_eq RentSysvar.codec_fixed]
  by_cases h : b.size < 17
  · simp [h, RentSysvar.byteSize, guard, failure, show ¬ 17 ≤ b.size by omega]
  · simp [h, RentSysvar.byteSize, guard, Nat.not_lt.mp h]

theorem RentSysvar.encode_eq (s : RentSysvar) : s.encode =
    (le 8 s.lamportsPerByteYear ++ le 8 s.exemptionThresholdBits).push s.burnPercent := by
  simp only [RentSysvar.encode, RentSysvar.codec, record_enc, Fields.bind_enc, Fields.field_enc,
    Fields.pure_enc, ByteArray.append_empty, ByteArray.append_assoc, ByteArray.push_eq_append]
  rfl

theorem LastRestartSlot.codec_fixed : LastRestartSlot.codec.Fixed 8 fun b pos => ⟨loadLE b pos 8⟩ :=
  map_fixed (uint_fixed 8)

theorem LastRestartSlot.decode_eq (b : ByteArray) : LastRestartSlot.decode b = (do
    guard (b.size == LastRestartSlot.byteSize)
    return ⟨loadLE b 0 8⟩ : Option LastRestartSlot) := by
  rw [LastRestartSlot.decode, Fixed.decodeExact_eq LastRestartSlot.codec_fixed]
  by_cases h : b.size = 8
  · simp [h, LastRestartSlot.byteSize, guard]
  · simp [h, LastRestartSlot.byteSize, guard, failure]

theorem LastRestartSlot.encode_eq (s : LastRestartSlot) : s.encode = le 8 s.slot := rfl

namespace CountedSysvar

/-- A counted sysvar read in place: the count, then `width`-byte entries. -/
def decodeAt (cap width : Nat) (read : ByteArray → Nat → α) (b : ByteArray) : Option (CountedSysvar α) := do
  guard (b.size ≥ 8)
  let n := loadLE b 0 8
  let stop := 8 + n * width
  guard (n ≤ cap && stop ≤ b.size)
  return ⟨(Array.range n).map fun i => read b (8 + width*i), b.extract stop b.size⟩

/-- A counted sysvar written entry by entry. -/
def encodeWith (write : α → ByteArray) (s : CountedSysvar α) :=
  s.entries.foldl (init := le 8 s.entries.size) (fun b e => b ++ write e) ++ s.trailing

theorem decode_codec {cap w : Nat} {entry : Codec α} {read : ByteArray → Nat → α} (h : entry.Fixed w read)
    (b : ByteArray) : (codec cap entry).decode b = decodeAt cap w read b := by
  simp only [Codec.decode, codec, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec]
  rw [show ({ b := b } : Rd) = { b := b, pos := 0 } from rfl, vec_fixed_dec h b 0]
  simp only [decodeAt, Nat.zero_add]
  by_cases h1 : b.size < 8
  · simp [h1, guard, failure, show ¬ 8 ≤ b.size by omega]
  · by_cases h2 : loadLE b 0 8 > cap
    · simp [h1, h2, guard, failure, show ¬ loadLE b 0 8 ≤ cap by omega]
    · by_cases h3 : b.size < 8 + loadLE b 0 8 * w
      · simp [h1, h2, h3, guard, failure, show ¬ 8 + loadLE b 0 8 * w ≤ b.size by omega]
      · simp [h1, h2, h3, guard, rest_dec, Nat.not_lt.mp h1, Nat.not_lt.mp h2, Nat.not_lt.mp h3]

theorem enc_codec (cap : Nat) (entry : Codec α) (s : CountedSysvar α) :
    (codec cap entry).enc s = encodeWith entry.enc s := by
  simp only [codec, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc, vec_enc, rest_enc,
    ByteArray.append_empty, encodeWith]
  rw [foldl_append_init entry.enc s.entries (le 8 s.entries.size)]

end CountedSysvar

theorem SlotHashesSysvar.decode_eq (b : ByteArray) : SlotHashesSysvar.decode b =
    CountedSysvar.decodeAt SlotHashesSysvar.capacity 40 (fun b off => (loadLE b off 8, b.extract (off+8) (off+40))) b :=
  CountedSysvar.decode_codec (prod_fixed (uint_fixed 8) (bytes_fixed 32)) b

theorem SlotHashesSysvar.encode_eq (s : SlotHashesSysvar) :
    s.encode = CountedSysvar.encodeWith (fun (slot, hash) => le 8 slot ++ hash) s :=
  CountedSysvar.enc_codec _ _ s

theorem RecentBlockhashes.decode_eq (b : ByteArray) : RecentBlockhashes.decode b =
    CountedSysvar.decodeAt RecentBlockhashes.capacity 40 (fun b off => (b.extract off (off+32), loadLE b (off+32) 8)) b :=
  CountedSysvar.decode_codec (prod_fixed (bytes_fixed 32) (uint_fixed 8)) b

theorem RecentBlockhashes.encode_eq (s : RecentBlockhashes) :
    s.encode = CountedSysvar.encodeWith (fun (hash, fee) => hash ++ le 8 fee) s :=
  CountedSysvar.enc_codec _ _ s

theorem StakeHistory.entryCodec_fixed : StakeHistory.entryCodec.Fixed 32 fun b off =>
    ⟨⟨loadLE b (off+8) 8, loadLE b (off+16) 8, loadLE b (off+24) 8⟩, loadLE b off 8⟩ :=
  record_fixed (Fields.bind_fixed (Fields.field_fixed (uint_fixed 8)) fun _ =>
    Fields.bind_fixed (Fields.field_fixed (uint_fixed 8)) fun _ =>
    Fields.bind_fixed (Fields.field_fixed (uint_fixed 8)) fun _ =>
    Fields.bind_fixed (Fields.field_fixed (uint_fixed 8)) fun _ => Fields.pure_fixed _)

theorem StakeHistory.decode_eq (b : ByteArray) : StakeHistory.decode b =
    CountedSysvar.decodeAt StakeHistory.capacity 32 (fun b off =>
      ⟨⟨loadLE b (off+8) 8, loadLE b (off+16) 8, loadLE b (off+24) 8⟩, loadLE b off 8⟩) b :=
  CountedSysvar.decode_codec StakeHistory.entryCodec_fixed b

theorem StakeHistory.entryCodec_enc (e : Epoch.Entry) : StakeHistory.entryCodec.enc e =
    le 8 e.epoch ++ le 8 e.effective ++ le 8 e.activating ++ le 8 e.deactivating := by
  simp only [StakeHistory.entryCodec, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc,
    ByteArray.append_empty, ByteArray.append_assoc]
  rfl

theorem StakeHistory.encode_eq (s : StakeHistory) : s.encode = CountedSysvar.encodeWith (fun e =>
    le 8 e.epoch ++ le 8 e.effective ++ le 8 e.activating ++ le 8 e.deactivating) s := by
  have h : StakeHistory.entryCodec.enc = fun e =>
      le 8 e.epoch ++ le 8 e.effective ++ le 8 e.activating ++ le 8 e.deactivating :=
    funext StakeHistory.entryCodec_enc
  rw [StakeHistory.encode, StakeHistory.codec, CountedSysvar.enc_codec, h]

theorem EpochSchedule.decode_eq (d : ByteArray) : EpochSchedule.decode d = (do
    guard (d.size ≥ EpochSchedule.byteSize && (d.get! 16).toNat ≤ 1)
    return { slotsPerEpoch := loadLE d 0 8, leaderScheduleSlotOffset := loadLE d 8 8
             warmup := d.get! 16 == 1, firstNormalEpoch := loadLE d 17 8
             firstNormalSlot := loadLE d 25 8 } : Option EpochSchedule) := by
  simp only [EpochSchedule.decode, Codec.decode, EpochSchedule.codec, EpochSchedule.layout, record_dec,
    Fields.bind_dec, Fields.field_dec, Fields.pure_dec, show u64 = uint 8 from rfl]
  rw [show ({ b := d } : Rd) = { b := d, pos := 0 } from rfl]
  simp only [uint_dec, bool_dec, Option.ite_none_bind, Option.ite_none_map, Option.bind_some, Option.map_some,
    Nat.zero_add, EpochSchedule.byteSize, guard, failure, UInt8.toNat_beq_one]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (simp_all; done) | (simp_all; omega)

theorem EpochSchedule.encode_eq (s : EpochSchedule) : s.encode =
    Bytes.le 8 s.slotsPerEpoch ++ Bytes.le 8 s.leaderScheduleSlotOffset ++
      Bytes.le 1 (if s.warmup then 1 else 0) ++ Bytes.le 8 s.firstNormalEpoch ++ Bytes.le 8 s.firstNormalSlot := by
  simp only [EpochSchedule.encode, EpochSchedule.codec, EpochSchedule.layout, record_enc, Fields.bind_enc,
    Fields.field_enc, Fields.pure_enc, ByteArray.append_empty, ByteArray.append_assoc]
  cases s.warmup <;> rfl

theorem EpochSchedule.encodeVm_eq (s : EpochSchedule) : s.encodeVm =
    Bytes.le 8 s.slotsPerEpoch ++ Bytes.le 8 s.leaderScheduleSlotOffset ++
      Bytes.le 8 (if s.warmup then 1 else 0) ++ Bytes.le 8 s.firstNormalEpoch ++ Bytes.le 8 s.firstNormalSlot := by
  simp only [EpochSchedule.encodeVm, EpochSchedule.vmCodec, EpochSchedule.layout, record_enc, Fields.bind_enc,
    Fields.field_enc, Fields.pure_enc, map_enc, ByteArray.append_empty, ByteArray.append_assoc]
  rfl

namespace EpochInflationAccount

/-- A budget's three `u64`s at `off`. -/
def budgetAt (b : ByteArray) (off : Nat) : InflationBudget :=
  ⟨loadLE b off 8, loadLE b (off+8) 8, loadLE b (off+16) 8⟩

theorem decode_eq (b : ByteArray) : decode b = (do
    guard (b.size ≥ 24 + 1)
    let previous ← match b.get! 24 with
      | 0 => do guard (b.size == 24 + 1); pure none
      | 1 => do guard (b.size == 2 * 24 + 1); pure (some (budgetAt b (24 + 1)))
      | _ => none
    return ⟨budgetAt b 0, previous⟩ : Option EpochInflationAccount) := by
  simp only [decode, Codec.decodeExact, codec, budgetCodec, record_dec, Fields.bind_dec, Fields.field_dec,
    Fields.pure_dec, show u64 = uint 8 from rfl]
  rw [show ({ b := b } : Rd) = { b := b, pos := 0 } from rfl]
  simp only [uint_dec, option_dec, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec,
    Option.ite_none_bind, Option.bind_some, Nat.zero_add, budgetAt, guard, failure]
  generalize b.get! 24 = x
  by_cases h0 : x = 0
  · subst h0
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (simp_all; done) | (simp_all; omega)
  · by_cases h1 : x = 1
    · subst h1
      repeat' split
      all_goals first | rfl | (exfalso; omega) | (simp_all; done) | (simp_all; omega)
    · have n0 : x.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp (by simp [e]))
      have n1 : x.toNat ≠ 1 := fun e => h1 (UInt8.toNat_inj.mp (by simp [e]))
      repeat' split
      all_goals first | rfl | (exfalso; omega) | (simp_all; done) | (simp_all; omega)

theorem encode_eq (s : EpochInflationAccount) : s.encode =
    let write (e : InflationBudget) := Bytes.le 8 e.maxReward ++ Bytes.le 8 e.slotsPerEpoch ++ Bytes.le 8 e.epoch
    match s.previous with
    | none => (write s.current).push 0
    | some e => (write s.current).push 1 ++ write e := by
  simp only [encode, codec, budgetCodec, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc,
    ByteArray.append_empty, ByteArray.append_assoc]
  cases s.previous with
  | none =>
    simp only [option, optional_enc_none, ByteArray.push_eq_append, ByteArray.append_assoc]
    rfl
  | some e =>
    simp only [option, optional_enc_some, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc,
      ByteArray.push_eq_append, ByteArray.append_empty, ByteArray.append_assoc]
    rfl

end EpochInflationAccount

theorem SlotHistory.decode_eq (b : ByteArray) : SlotHistory.decode b = (do
    guard (b.size ≥ 17)
    let (bits, off) ← match b.get! 0 with
      | 0 => pure (none, 1)
      | 1 => do
        let endBits := 9 + 8 * loadLE b 1 8
        guard (endBits + 16 ≤ b.size)
        pure (some (b.extract 9 endBits), endBits)
      | _ => none
    return ⟨bits, loadLE b off 8, loadLE b (off+8) 8, b.extract (off+16) b.size⟩ : Option SlotHistory) := by
  simp only [SlotHistory.decode, Codec.decode, SlotHistory.codec, record_dec, Fields.bind_dec, Fields.field_dec,
    Fields.pure_dec, show u64 = uint 8 from rfl]
  rw [show ({ b := b } : Rd) = { b := b, pos := 0 } from rfl]
  simp only [uint_dec, option_dec, sized, Read.bind_apply, Rd.take_eq, Option.ite_none_bind, Option.ite_none_map,
    Option.bind_some, Nat.zero_add, guard, failure]
  generalize b.get! 0 = x
  by_cases h0 : x = 0
  · subst h0
    simp only [show (0 : UInt8).toNat = 0 from rfl, uint_dec, rest_dec, Option.ite_none_bind,
      Option.ite_none_map, Option.bind_some, Option.map_some]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (simp_all; done) | (simp_all; omega)
  · by_cases h1 : x = 1
    · subst h1
      simp only [show (1 : UInt8).toNat = 1 from rfl, uint_dec, rest_dec, Option.ite_none_bind,
        Option.ite_none_map, Option.bind_some, Option.map_some]
      generalize loadLE b 1 8 = c
      have e : 1 + 8 + c * 8 = 9 + 8 * c := by omega
      rw [e]
      by_cases h : 9 + 8 * c + 16 ≤ b.size
      · simp only [show ¬ b.size < 1 by omega, show ¬ b.size < 1 + 8 by omega, show ¬ b.size < 9 + 8 * c by omega,
          show ¬ b.size < 9 + 8 * c + 8 by omega, show ¬ b.size < 9 + 8 * c + 8 + 8 by omega, ite_false]
        simp [show 9 + (8 * c + 16) ≤ b.size by omega, show 17 ≤ b.size by omega, Nat.add_assoc]
      · have hr : ¬ (9 + 8 * c + 16 ≤ b.size) := h
        simp only [hr, ite_false]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | simp
    · have n0 : x.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp (by simp [e]))
      have n1 : x.toNat ≠ 1 := fun e => h1 (UInt8.toNat_inj.mp (by simp [e]))
      generalize x.toNat = n at n0 n1 ⊢
      obtain _ | _ | n := n
      · exact absurd rfl n0
      · exact absurd rfl n1
      · split <;> simp

theorem SlotHistory.encode_eq (s : SlotHistory) : s.encode =
    let head := match s.bits with
      | none => ByteArray.mk #[0]
      | some bits => ByteArray.mk #[1] ++ le 8 (bits.size / 8) ++ bits
    head ++ le 8 s.bitLength ++ le 8 s.nextSlot ++ s.trailing := by
  simp only [SlotHistory.encode, SlotHistory.codec, record_enc, Fields.bind_enc, Fields.field_enc,
    Fields.pure_enc, rest_enc, ByteArray.append_empty, ByteArray.append_assoc]
  cases s.bits with
  | none => simp only [option, optional_enc_none]; rfl
  | some bits => simp only [option, optional_enc_some, sized, ByteArray.append_assoc]; rfl

/-! ## Only canonical bytes decode

Each sysvar that `sol_get_sysvar` serves re-encodes to the bytes it was decoded
from: the first `byteSize` bytes for the fixed-size ones, all of them for the
counted ones (whose trailing bytes are kept). -/

/-- A word read from the data is below `2^64`. -/
private theorem loadLE8_lt (d : ByteArray) (off : Nat) : loadLE d off 8 < 2 ^ 64 :=
  Nat.lt_of_lt_of_eq (loadLE_lt d off 8) (by decide)

theorem ClockSysvar.encode_of_decode {d : ByteArray} {s : ClockSysvar} (h : ClockSysvar.decode d = some s) :
    s.encode = d.extract 0 ClockSysvar.byteSize := by
  rw [ClockSysvar.decode_eq] at h
  by_cases hs : 40 ≤ d.size
  · simp [ClockSysvar.byteSize, guard, hs] at h
    subst h
    rw [ClockSysvar.encode_eq]
    simp only [loadLE64, UInt64.toUInt64_toInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (loadLE8_lt _ _)]
    simp (disch := omega) only [Bytes.le_loadLE]
    simp [ClockSysvar.byteSize, ByteArray.extract_append_extract]
  · simp [ClockSysvar.byteSize, guard, hs, failure] at h

theorem RentSysvar.encode_of_decode {d : ByteArray} {s : RentSysvar} (h : RentSysvar.decode d = some s) :
    s.encode = d.extract 0 RentSysvar.byteSize := by
  rw [RentSysvar.decode_eq] at h
  by_cases hs : 17 ≤ d.size
  · simp [RentSysvar.byteSize, guard, hs] at h
    subst h
    rw [RentSysvar.encode_eq, ByteArray.push_eq_append, ByteArray.mk_get!_eq_extract d 16 (by omega)]
    simp (disch := omega) only [Bytes.le_loadLE]
    simp [RentSysvar.byteSize, ByteArray.extract_append_extract]
  · simp [RentSysvar.byteSize, guard, hs, failure] at h

theorem LastRestartSlot.encode_of_decode {d : ByteArray} {s : LastRestartSlot}
    (h : LastRestartSlot.decode d = some s) : s.encode = d := by
  rw [LastRestartSlot.decode_eq] at h
  by_cases hs : d.size = 8
  · simp [LastRestartSlot.byteSize, guard, hs] at h
    subst h
    rw [LastRestartSlot.encode_eq, Bytes.le_loadLE d 0 8 (by omega), ← hs, Nat.zero_add, ByteArray.extract_zero_size]
  · simp [LastRestartSlot.byteSize, guard, hs, failure] at h

theorem EpochSchedule.encode_of_decode {d : ByteArray} {s : EpochSchedule} (h : EpochSchedule.decode d = some s) :
    s.encode = d.extract 0 EpochSchedule.byteSize := by
  rw [EpochSchedule.decode_eq] at h
  by_cases hs : 33 ≤ d.size ∧ (d.get! 16).toNat ≤ 1
  · simp [EpochSchedule.byteSize, guard, hs] at h
    subst h
    rw [EpochSchedule.encode_eq]
    have hb : (if (d.get! 16 == 1) = true then 1 else 0) = loadLE d 16 1 := by
      simp only [loadLE, Nat.mul_zero, Nat.add_zero]
      have := hs.2
      by_cases e : d.get! 16 = 1
      · simp [e]
      · have : (d.get! 16).toNat ≠ 1 := fun x => e (UInt8.toNat_inj.mp (by simp [x]))
        simp [e]; omega
    rw [hb]
    simp (disch := omega) only [Bytes.le_loadLE]
    simp [EpochSchedule.byteSize, ByteArray.extract_append_extract]
  · exfalso
    simp only [EpochSchedule.byteSize, guard, failure] at h
    split at h
    next hc => exact hs (by simpa using hc)
    next => simp at h

namespace CountedSysvar

/-- Entries written back one after another give the bytes they were read from. -/
theorem foldl_entries {b : ByteArray} {w : Nat} {read : ByteArray → Nat → α} {write : α → ByteArray}
    (hrw : ∀ off, off + w ≤ b.size → write (read b off) = b.extract off (off + w)) :
    ∀ k, 8 + w * k ≤ b.size →
      (List.range k).foldl (fun acc i => acc ++ write (read b (8 + w * i))) (b.extract 0 8) =
        b.extract 0 (8 + w * k)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Nat.mul_succ] at hk
    rw [List.range_succ, List.foldl_append, foldl_entries hrw k (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hrw (8 + w * k) (by omega), ByteArray.extract_append_extract, Nat.mul_succ]
    congr 1 <;> omega

theorem encodeWith_of_decodeAt {cap w : Nat} {read : ByteArray → Nat → α} {write : α → ByteArray}
    (hrw : ∀ b off, off + w ≤ b.size → write (read b off) = b.extract off (off + w))
    {b : ByteArray} {s : CountedSysvar α} (h : decodeAt cap w read b = some s) : encodeWith write s = b := by
  unfold decodeAt at h
  by_cases h1 : 8 ≤ b.size
  · by_cases h2 : loadLE b 0 8 ≤ cap ∧ 8 + loadLE b 0 8 * w ≤ b.size
    · simp [guard, h1, h2] at h
      subst h
      simp only [encodeWith]
      rw [← Array.foldl_toList, Array.toList_map, Array.toList_range, List.foldl_map, Array.size_map,
        Array.size_range, Bytes.le_loadLE b 0 8 h1, Nat.zero_add,
        foldl_entries (hrw b) _ (by rw [Nat.mul_comm]; exact h2.2), Nat.mul_comm, ByteArray.extract_append_extract]
      simp
    · exfalso
      simp [guard, failure, h1] at h
      simp [h2] at h
  · simp [guard, h1, failure] at h

end CountedSysvar

theorem SlotHashesSysvar.encode_of_decode {d : ByteArray} {s : SlotHashesSysvar}
    (h : SlotHashesSysvar.decode d = some s) : s.encode = d := by
  rw [SlotHashesSysvar.decode_eq] at h
  rw [SlotHashesSysvar.encode_eq]
  refine CountedSysvar.encodeWith_of_decodeAt (fun b off hoff => ?_) h
  show le 8 (loadLE b off 8) ++ b.extract (off + 8) (off + 40) = _
  rw [Bytes.le_loadLE b off 8 (by omega), ByteArray.extract_append_extract]
  congr 1 <;> omega

theorem StakeHistory.encode_of_decode {d : ByteArray} {s : StakeHistory}
    (h : StakeHistory.decode d = some s) : s.encode = d := by
  rw [StakeHistory.decode_eq] at h
  rw [StakeHistory.encode_eq]
  refine CountedSysvar.encodeWith_of_decodeAt (fun b off hoff => ?_) h
  simp only [Bytes.le_loadLE b off 8 (by omega), Bytes.le_loadLE b (off + 8) 8 (by omega),
    Bytes.le_loadLE b (off + 16) 8 (by omega), Bytes.le_loadLE b (off + 24) 8 (by omega), Nat.add_assoc,
    Nat.reduceAdd]
  simp (disch := omega) only [ByteArray.extract_adjacent]

end Svm
