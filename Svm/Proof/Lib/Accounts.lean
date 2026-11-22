import Svm.Proof.Codec
import Svm.Proof.ByteFrame
import Svm.Spec.Txn.Alut
import Svm.Spec.Runtime.StakeDelegation

/-!
# Account views as bytes

The codec-built views of a stake account's delegation and of an address
lookup table's header, restated as they were written by hand before codecs:
fixed offsets into the account data.
-/

namespace Svm

open Bincode Codec

theorem StakeDelegation.decode_eq (b : ByteArray) : StakeDelegation.decode b = (do
    guard (b.size ≥ 197 && loadLE b 0 4 == 2)
    let vote ← Pubkey.ofBytes? (b.extract 124 156)
    return ⟨vote, loadLE b 156 8, loadLE b 164 8, loadLE b 172 8, loadLE b 188 8⟩ : Option StakeDelegation) := by
  simp only [StakeDelegation.decode, Codec.decode, StakeDelegation.codec, StakeDelegation.metaSize, record_dec,
    Fields.bind_dec, Fields.field_dec, Fields.pure_dec, show u64 = uint 8 from rfl, show u32 = uint 4 from rfl]
  rw [show ({ b := b } : Rd) = { b := b, pos := 0 } from rfl]
  simp only [tag_dec, uint_dec, skip_dec, key_dec, Option.bind_some, Nat.zero_add, guard, failure, Option.ite_none_map,
    Option.ite_bind, Option.bind_none, Option.bind_map, Function.comp_def]
  generalize Pubkey.ofBytes? (b.extract 124 156) = k
  by_cases h : b.size < 197
  · cases k <;> simp [h, show ¬ 197 ≤ b.size by omega]
  · cases k <;> by_cases t : loadLE b 0 4 = 2 <;>
      simp [h, t, show 197 ≤ b.size by omega, show ¬ b.size < 4 by omega] <;> omega

namespace StakeDelegation

theorem writeReward_layout (b : ByteArray) (amount observed : Nat) (deactivate : Option Nat) :
    writeReward b amount observed deactivate =
      let b := storeLE (storeLE b 156 amount 8) 188 observed 8
      match deactivate with
      | some epoch => storeLE b 172 epoch 8
      | none => b := rfl

private theorem decode_if (b : ByteArray) : decode b =
    if 197 ≤ b.size ∧ loadLE b 0 4 = 2 then (Pubkey.ofBytes? (b.extract 124 156)).map fun vote =>
      ⟨vote, loadLE b 156 8, loadLE b 164 8, loadLE b 172 8, loadLE b 188 8⟩ else none := by
  rw [decode_eq]
  by_cases hc : 197 ≤ b.size ∧ loadLE b 0 4 = 2
  · simp only [hc, and_self, guard, failure, decide_true, beq_self_eq_true, Bool.and_self, ite_true]
    cases Pubkey.ofBytes? (b.extract 124 156) <;> rfl
  · have : (decide (b.size ≥ 197) && loadLE b 0 4 == 2) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
    simp only [this, hc, guard, failure, Bool.false_eq_true, ite_false]
    rfl

/-- A payout changes the delegated amount, the credits observed and, when
given, the deactivation epoch, and nothing else that the codec reads. -/
theorem decode_writeReward {b : ByteArray} {s : StakeDelegation} (h : decode b = some s)
    (amount observed : Nat) (deactivate : Option Nat) :
    decode (writeReward b amount observed deactivate) = some { s with
      amount := amount % 2 ^ 64, observed := observed % 2 ^ 64
      deactivation := (deactivate.map (· % 2 ^ 64)).getD s.deactivation } := by
  rw [decode_if] at h ⊢
  by_cases hc : 197 ≤ b.size ∧ loadLE b 0 4 = 2
  · simp only [hc, and_self, ite_true, Option.map_eq_some_iff] at h
    obtain ⟨vote, hv, rfl⟩ := h
    cases deactivate <;>
    simp (disch := ((try simp only [storeLE_size]); omega)) only [writeReward_layout, storeLE_size,
      loadLE_storeLE_disjoint, loadLE_storeLE, extract_storeLE_disjoint, hc, hv, and_self, ite_true,
      Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, show (256 : Nat) ^ 8 = 2 ^ 64 from rfl]
  · simp only [hc, ite_false, reduceCtorEq] at h

/-- A payout writes only those three fields: the metadata, the activation
epoch, the warmup rate, the flags and any trailing bytes keep their bytes. -/
theorem writeReward_frame (b : ByteArray) (amount observed : Nat) (deactivate : Option Nat) :
    ByteFrame b (writeReward b amount observed deactivate) fun i =>
      ByteFrame.span 156 8 i ∨ ByteFrame.span 172 8 i ∨ ByteFrame.span 188 8 i := by
  have store (e : ByteArray) (off v : Nat) (h : off = 156 ∨ off = 172 ∨ off = 188) :
      ByteFrame e (storeLE e off v 8) fun i =>
        ByteFrame.span 156 8 i ∨ ByteFrame.span 172 8 i ∨ ByteFrame.span 188 8 i :=
    (ByteFrame.store e off v 8).weaken fun i _ hi => by
      rcases h with rfl | rfl | rfl <;> simp only [hi, true_or, or_true]
  rw [writeReward_layout]
  cases deactivate with
  | none => exact (store _ _ _ (by omega)).trans (store _ _ _ (by omega))
  | some epoch =>
    exact ((store _ _ _ (by omega)).trans (store _ _ _ (by omega))).trans (store _ _ _ (by omega))

end StakeDelegation

theorem LookupTableMeta.decode_eq (d : ByteArray) : LookupTableMeta.decode d =
    if d.size < 22 || loadLE d 0 4 ≠ 1 then none
    else
      let hasAuth := (d.get! 21).toNat
      if hasAuth > 1 || d.size < 22 + 32 * hasAuth + 2 then none
      else some { deactivationSlot := loadLE d 4 8, lastExtendedSlot := loadLE d 12 8
                  lastExtendedSlotStartIndex := (d.get! 20).toNat } := by
  simp only [LookupTableMeta.decode, Codec.decode, LookupTableMeta.codec, record_dec, Fields.bind_dec,
    Fields.field_dec, Fields.pure_dec, show u64 = uint 8 from rfl, show u32 = uint 4 from rfl,
    show u8 = uint 1 from rfl]
  rw [show ({ b := d } : Rd) = { b := d, pos := 0 } from rfl]
  simp only [tag_dec, uint_dec, option_dec, Option.bind_some, Nat.zero_add, Option.ite_none_map,
    Option.ite_bind, Option.bind_none, Nat.reduceAdd]
  rw [show loadLE d 20 1 = (d.get! 20).toNat by simp [loadLE]]
  generalize (d.get! 21).toNat = x
  match x with
  | 0 =>
    simp only [skip_dec, Option.bind_some, Option.ite_none_bind]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (simp_all; done) | (simp_all; omega)
  | 1 =>
    simp only [key_dec_at, skip_dec, Option.bind_some, Option.ite_none_bind]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (simp_all; done) | (simp_all; omega)
  | x + 2 =>
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (simp_all; done) | (simp_all; omega)

end Svm
