import Svm.Proof.Codec
import Svm.Spec.Program.Precompile
import Svm.Spec.Loader.Elf

/-!
# Precompile offsets records as bytes

The records read with their codecs are the reads at literal offsets made
before, and each codec is as wide as the record size the precompile steps by.
The ELF header's `e_flags`, which the upgradeable loader reads, ends at
`Ehdr.flagsEnd`.
-/

namespace Svm.Precompile

open Bincode Codec

theorem records16_read (d : ByteArray) (o : Nat) : records16.codec.readAt records16.size d o =
    { sigOff := loadLE d o 2, sigIx := loadLE d (o + 2) 2, keyOff := loadLE d (o + 4) 2
      keyIx := loadLE d (o + 6) 2, msgOff := loadLE d (o + 8) 2, msgSz := loadLE d (o + 10) 2
      msgIx := loadLE d (o + 12) 2 } := by
  show offsets16.readAt 14 d o = _
  rw [readAt_fixed (c := offsets16) (by unfold offsets16; codec_fixed) (by decide)]
  split <;> simp only [Bytes.loadLE_append_zeros, Nat.add_assoc, Nat.reduceAdd]

theorem records8_read (d : ByteArray) (o : Nat) : records8.codec.readAt records8.size d o =
    { sigOff := loadLE d o 2, sigIx := loadLE d (o + 2) 1, keyOff := loadLE d (o + 3) 2
      keyIx := loadLE d (o + 5) 1, msgOff := loadLE d (o + 6) 2, msgSz := loadLE d (o + 8) 2
      msgIx := loadLE d (o + 10) 1 } := by
  show offsets8.readAt 11 d o = _
  rw [readAt_fixed (c := offsets8) (by unfold offsets8; codec_fixed) (by decide)]
  split <;> simp only [Bytes.loadLE_append_zeros, Nat.add_assoc, Nat.reduceAdd]

end Svm.Precompile

namespace Svm.Elf
open Bincode Codec

/-- `e_flags` is the four bytes before `Ehdr.flagsEnd`. -/
theorem Ehdr.flags_read (b : ByteArray) (off : Nat) :
    (Ehdr.read b off).flags = loadLE b (off + Ehdr.flagsEnd - 4) 4 := by
  rw [Ehdr.read, readAt_fixed (c := Ehdr.codec) (by unfold Ehdr.codec; codec_fixed) (by decide)]
  rw [show off + Ehdr.flagsEnd - 4 = off + 48 by simp only [Ehdr.flagsEnd]; omega]
  split <;> simp only [Bytes.loadLE_append_zeros, Nat.add_assoc, Nat.reduceAdd]

end Svm.Elf
