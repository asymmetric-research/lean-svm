import Svm.Proof.Codec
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
