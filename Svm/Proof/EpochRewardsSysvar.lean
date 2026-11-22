import Svm.Spec.SlotBank
import Svm.Proof.Memory

/-! Byte contracts for epoch-reward accounting. State them against the
original bincode operations, independently of the codec's layout constants. -/
namespace Svm.EpochRewardsSysvar

theorem decode_layout (d : ByteArray) : decode d =
    (if d.size ≥ 81 && (d.get! 80).toNat ≤ 1 then some {
      distributionStartHeight := loadLE d 0 8, partitionCount := loadLE d 8 8
      parentBlockhash := d.extract 16 48, totalPoints := loadLE d 48 16
      totalRewards := loadLE d 64 8, distributedRewards := loadLE d 72 8
      active := d.get! 80 == 1 } else none) := rfl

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
    ByteArray.mk #[if s.active then 1 else 0] := rfl

theorem writeDistributed_layout (d : ByteArray) (n : Nat) :
    writeDistributed d n = storeLE (d.extract 0 81) 72 n 8 := rfl

theorem deactivate_layout (d : ByteArray) :
    deactivate d = (d.extract 0 81).set! 80 0 := rfl

private theorem equal_word_bytes (a b : ByteArray) (i j n : Nat)
    (h : loadLE a i n = loadLE b j n) (k : Nat) (hk : k < n) :
    a.get! (i+k) = b.get! (j+k) := by
  induction n generalizing i j k with
  | zero => omega
  | succ n ih =>
    simp only [loadLE] at h
    have := (a.get! i).toNat_lt
    have := (b.get! j).toNat_lt
    cases k with
    | zero => simp only [Nat.add_zero]; apply UInt8.toNat_inj.mp; omega
    | succ k => simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (i+1) (j+1) (by omega) k (by omega)

/-- Reading a whole little-endian field and writing it back preserves every byte. -/
private theorem reencode_field (d : ByteArray) (off n : Nat) (h : off+n ≤ d.size) :
    SlotBank.le n (loadLE d off n) = d.extract off (off+n) := by
  let bytes := SlotBank.le n (loadLE d off n)
  have left : bytes.size = n := by
    unfold bytes SlotBank.le
    rw [storeLE_size]
    apply Array.size_replicate
  have right : (d.extract off (off+n)).size = n := by simp [ByteArray.size_extract, Nat.min_eq_left h]
  have word : loadLE bytes 0 n = loadLE d off n :=
    loadLE_storeLE_self _ _ _ _ (by simp [Bytes.zeros, ByteArray.size]) (loadLE_lt ..)
  apply bytes_eq_of_loadLE (left.trans right.symm)
  intro i hi
  change i < bytes.size at hi
  simp only [loadLE, Nat.mul_zero, Nat.add_zero]
  rw [getByte_extract d off (off+n) i (by omega)]
  simpa only [Nat.zero_add] using congrArg UInt8.toNat (equal_word_bytes bytes d 0 off n word i (by omega))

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
  simp (disch := omega) only [reencode_field, flag]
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
