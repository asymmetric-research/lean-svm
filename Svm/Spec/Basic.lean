/-!
# Basic machine types

Machine words are `BitVec` so that `bv_decide`, `bv_omega` and the `simp`
bitvector normal forms apply directly.  Sizes, program counters and compute
units are `Nat` so that `omega` applies.
-/

namespace Svm

abbrev U8  := BitVec 8
abbrev U16 := BitVec 16
abbrev U32 := BitVec 32
abbrev U64 := BitVec 64

/-- Zero-extend a 32-bit value to 64 bits (C: `(ulong)(uint)x`). -/
@[inline] def zx32 (x : U32) : U64 := x.setWidth 64

/-- Sign-extend a 32-bit value to 64 bits (C: `(ulong)(long)(int)x`). -/
@[inline] def sx32 (x : U32) : U64 := x.signExtend 64

/-- Low 32 bits of a 64-bit value (C: `(uint)x`). -/
@[inline] def lo32 (x : U64) : U32 := x.setWidth 32

/-- Byte swaps (C: `fd_ushort_bswap`, `fd_uint_bswap`, `fd_ulong_bswap`). -/
def bswap16 (x : U16) : U16 := x.extractLsb' 0 8 ++ x.extractLsb' 8 8
def bswap32 (x : U32) : U32 := bswap16 (x.extractLsb' 0 16) ++ bswap16 (x.extractLsb' 16 16)
def bswap64 (x : U64) : U64 := bswap32 (x.extractLsb' 0 32) ++ bswap32 (x.extractLsb' 32 32)

/-- High 64 bits of the unsigned 128-bit product. -/
def umulHi (a b : U64) : U64 :=
  ((a.setWidth 128 * b.setWidth 128) >>> 64).setWidth 64

/-- High 64 bits of the signed 128-bit product. -/
def smulHi (a b : U64) : U64 :=
  ((a.signExtend 128 * b.signExtend 128) >>> 64).setWidth 64

end Svm
