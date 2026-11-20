import Svm.Spec.Loader.Elf

namespace Svm.Elf

/-- `rd` in 64-bit arithmetic; exact for `n ≤ 8`. -/
def rd64 (b : ByteArray) (off : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => (byteAt b off).toUInt64 + 256 * rd64 b (off + 1) n

theorem rd64_toNat (b : ByteArray) (off n : Nat) (hn : n ≤ 8) : (rd64 b off n).toNat = rd b off n := by
  induction n generalizing off with
  | zero => simp [rd64, rd]
  | succ n ih =>
    have h := ih (off + 1) (by omega)
    have hlt := rd_lt b (off + 1) n
    have hb := (byteAt b off).toNat_lt
    have hp : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h7 : (256 : Nat) ^ 7 = 72057594037927936 := by decide
    simp only [rd64, rd, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, h]
    have h256 : (256 : UInt64).toNat = 256 := by decide
    rw [h256]
    omega


/-- A copy of `rd` for the reads `rd64` does not cover. -/
def rdWide (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (byteAt b off).toNat + 256 * rdWide b (off + 1) n

def rdFast (b : ByteArray) (off n : Nat) : Nat :=
  if n ≤ 8 then (rd64 b off n).toNat else rdWide b off n

theorem rdWide_eq (b : ByteArray) (off n : Nat) : rdWide b off n = rd b off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp [rdWide, rd, ih]

@[csimp] theorem rd_eq_rdFast : @rd = @rdFast := by
  funext b off n
  unfold rdFast
  split
  · exact (rd64_toNat b off n (by assumption)).symm
  · exact (rdWide_eq b off n).symm

/-- `rd64 b off 8` unrolled (`rd64_eight`), without the eight recursive
calls per word. -/
def rd64Word (b : ByteArray) (off : Nat) : UInt64 :=
  let g (k : Nat) : UInt64 := (byteAt b (off + k)).toUInt64
  g 0 + 256 * (g 1 + 256 * (g 2 + 256 * (g 3 + 256 * (g 4 + 256 * (g 5 + 256 * (g 6 + 256 * (g 7 + 256 * 0)))))))

theorem rd64_eight (b : ByteArray) (off : Nat) : rd64 b off 8 = rd64Word b off := by
  simp only [rd64, rd64Word, Nat.add_assoc, Nat.add_zero]

/-- `Loaded.textWords` as compiled (`textWords_eq_textWordsFast`). -/
def Loaded.textWordsFast (l : Loaded) : Array UInt64 :=
  (Array.range l.textCnt).map fun i => rd64Word l.image (l.textAt + 8 * i)

@[csimp] theorem textWords_eq_textWordsFast : @Loaded.textWords = @Loaded.textWordsFast := by
  funext l
  unfold Loaded.textWords Loaded.textWordsFast
  apply congrArg (fun (f : Nat → UInt64) => (Array.range l.textCnt).map f)
  funext i
  rw [← rd64_eight, ← rd64_toNat _ _ 8 (by decide), UInt64.ofNat_toNat]

end Svm.Elf
