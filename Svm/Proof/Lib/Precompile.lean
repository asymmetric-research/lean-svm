import Svm.Proof.Codec
import Svm.Spec.Program.Precompile

/-!
# Precompile offsets records as bytes

The records read with their codecs are the reads at literal offsets made
before, and each codec is as wide as the record size the precompile steps by.
-/

namespace Svm.Precompile

open Bincode Codec

theorem offsets16_read (d : ByteArray) (o : Nat) : offsets16.readAt 14 d o =
    { sigOff := loadLE d o 2, sigIx := loadLE d (o + 2) 2, keyOff := loadLE d (o + 4) 2
      keyIx := loadLE d (o + 6) 2, msgOff := loadLE d (o + 8) 2, msgSz := loadLE d (o + 10) 2
      msgIx := loadLE d (o + 12) 2 } := by
  rw [readAt_fixed (c := offsets16) (by unfold offsets16; codec_fixed) (by decide)]
  split <;> simp only [Bytes.loadLE_append_zeros, Nat.add_assoc, Nat.reduceAdd]

theorem offsets8_read (d : ByteArray) (o : Nat) : offsets8.readAt 11 d o =
    { sigOff := loadLE d o 2, sigIx := loadLE d (o + 2) 1, keyOff := loadLE d (o + 3) 2
      keyIx := loadLE d (o + 5) 1, msgOff := loadLE d (o + 6) 2, msgSz := loadLE d (o + 8) 2
      msgIx := loadLE d (o + 10) 1 } := by
  rw [readAt_fixed (c := offsets8) (by unfold offsets8; codec_fixed) (by decide)]
  split <;> simp only [Bytes.loadLE_append_zeros, Nat.add_assoc, Nat.reduceAdd]

end Svm.Precompile
