import Svm.Spec.SlotBank
import Svm.Proof.Codec

/-! Byte contracts for epoch-reward accounting. State them against the
original bincode operations, independently of the codec's layout constants. -/
namespace Svm.EpochRewardsSysvar

theorem decode_layout (d : ByteArray) : decode d =
    (if d.size ≥ 81 && (d.get! 80).toNat ≤ 1 then some {
      distributionStartHeight := loadLE d 0 8, partitionCount := loadLE d 8 8
      parentBlockhash := d.extract 16 48, totalPoints := loadLE d 48 16
      totalRewards := loadLE d 64 8, distributedRewards := loadLE d 72 8
      active := d.get! 80 == 1 } else none) := by
  open Bincode Codec in
  simp only [decode, Codec.decode, codec, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec,
    show u64 = uint 8 from rfl, show u128 = uint 16 from rfl]
  rw [show ({ b := d } : Bincode.Rd) = { b := d, pos := 0 } from rfl]
  simp only [Bincode.Codec.uint_dec, Bincode.Codec.bool_dec, Bincode.Codec.bytes_dec, Bincode.Rd.take_eq,
    Option.ite_none_bind, Option.ite_none_map, Option.bind_some, Option.map_some, Nat.zero_add,
    UInt8.toNat_beq_one]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (simp_all; done) | (simp_all; omega)

/-- Exactly the old distribution guard, including inactive, malformed and
short accounts. No condition is imposed on bytes after the flag. -/
theorem active_iff (d : ByteArray) :
    (decode d).any (·.active) = !(d.size < 81 || d.get! 80 != 1) := by
  by_cases len : 81 ≤ d.size
  · by_cases flag : d.get! 80 = 1
    · simp [decode_layout, len, Nat.not_lt_of_ge len, flag]
    · have ne := beq_eq_false_iff_ne.mpr flag
      simp [decode_layout, len, Nat.not_lt_of_ge len, bne, ne]
      split <;> rfl
  · simp [decode_layout, len, Nat.lt_of_not_ge len]

/-- The initializer writes the original bytes even on model inputs where
the supplied blockhash has a nonstandard length or the counters truncate. -/
theorem encode_layout (s : EpochRewardsSysvar) : s.encode =
    SlotBank.le 8 s.distributionStartHeight ++ SlotBank.le 8 s.partitionCount ++ s.parentBlockhash ++
    SlotBank.le 16 s.totalPoints ++ SlotBank.le 8 s.totalRewards ++ SlotBank.le 8 s.distributedRewards ++
    ByteArray.mk #[if s.active then 1 else 0] := by
  open Bincode Codec in
  simp only [encode, codec, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc,
    ByteArray.append_empty, ByteArray.append_assoc]
  rfl

theorem writeDistributed_layout (d : ByteArray) (n : Nat) :
    writeDistributed d n = storeLE (d.extract 0 81) 72 n 8 := rfl

theorem deactivate_layout (d : ByteArray) :
    deactivate d = (d.extract 0 81).set! 80 0 := rfl

/-- An accepted account round-trips byte-for-byte, excluding trailing data.
This covers inactive accounts as well as active accounts with nonzero points. -/
theorem encode_of_decode {d : ByteArray} {s : EpochRewardsSysvar} (h : decode d = some s) :
    s.encode = d.extract 0 81 := by
  rw [decode_layout] at h
  split at h <;> try contradiction
  rename_i valid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
  cases h
  have flag : (ByteArray.mk #[if d.get! 80 == 1 then 1 else 0]) = d.extract 80 81 := by
    have room : 80 < d.size := by omega
    have eqByte : d.get! 80 = d[80] := by
      change d.data[80]! = d.data[80]'room
      exact getElem!_pos ..
    rw [ByteArray.extract_add_one (i := 80) (by omega), ← eqByte]
    have h01 : d.get! 80 = 0 ∨ d.get! 80 = 1 := by
      have h01 : (d.get! 80).toNat = 0 ∨ (d.get! 80).toNat = 1 := by omega
      exact h01.imp UInt8.toNat_inj.mp UInt8.toNat_inj.mp
    rcases h01 with hz | ho
    · rw [hz]; rfl
    · rw [ho]; rfl
  rw [encode_layout]
  simp (disch := omega) only [Bytes.le_loadLE, flag]
  simp

/-- A payout writes precisely its u64 and drops any suffix; even the u128
points field and the active flag retain their original bytes. -/
theorem writeDistributed_fields (d : ByteArray) (n : Nat) (h : 81 ≤ d.size) :
    let out := writeDistributed d n
    out.size = 81 ∧ loadLE out 72 8 = n % 2^64 ∧
      ∀ i < 81, (i < 72 ∨ 80 ≤ i) → out.get! i = d.get! i := by
  rw [writeDistributed_layout]
  have hs : (d.extract 0 81).size = 81 := by simp [ByteArray.size_extract, Nat.min_eq_left h]
  refine ⟨(storeLE_size ..).trans hs, loadLE_storeLE _ _ _ _ (by omega), ?_⟩
  intro i hi away
  rw [getByte_storeLE_outside _ _ _ _ _ away, getByte_extract _ _ _ _ (by omega), Nat.zero_add]

end Svm.EpochRewardsSysvar
