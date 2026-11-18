/-!
# Basic machine types

Machine words are the fixed-width unsigned integers: what is a `ulong` in
the clients is a `UInt64` here.  They compile to machine words, and they are
bitvectors underneath (`UInt64.toBitVec`), so `bv_decide` applies to goals
about them.  Signed operations go through `Int64` and friends.  Sizes,
program counters and compute units are `Nat` so that `omega` applies.
-/

namespace Svm

abbrev U8  := UInt8
abbrev U16 := UInt16
abbrev U32 := UInt32
abbrev U64 := UInt64

/-- Zero-extend a 32-bit value to 64 bits (C: `(ulong)(uint)x`). -/
@[inline] def zx32 (x : U32) : U64 := x.toUInt64

/-- Sign-extend a 32-bit value to 64 bits (C: `(ulong)(long)(int)x`). -/
@[inline] def sx32 (x : U32) : U64 := x.toInt32.toInt64.toUInt64

/-- Sign-extend a 16-bit value to 64 bits (C: `(ulong)(long)(short)x`). -/
@[inline] def sx16 (x : U16) : U64 := x.toInt16.toInt64.toUInt64

/-- Low 32 bits of a 64-bit value (C: `(uint)x`). -/
@[inline] def lo32 (x : U64) : U32 := x.toUInt32

/-- Byte swaps (C: `fd_ushort_bswap`, `fd_uint_bswap`, `fd_ulong_bswap`). -/
def bswap16 (x : U16) : U16 := (x <<< 8) ||| (x >>> 8)
def bswap32 (x : U32) : U32 :=
  ((bswap16 x.toUInt16).toUInt32 <<< 16) ||| (bswap16 (x >>> 16).toUInt16).toUInt32
def bswap64 (x : U64) : U64 :=
  ((bswap32 x.toUInt32).toUInt64 <<< 32) ||| (bswap32 (x >>> 32).toUInt32).toUInt64

/-- High 64 bits of the unsigned 128-bit product. -/
def umulHi (a b : U64) : U64 := UInt64.ofNat ((a.toNat * b.toNat) >>> 64)

/-- High 64 bits of the signed 128-bit product. -/
def smulHi (a b : U64) : U64 :=
  (Int64.ofInt ((a.toInt64.toInt * b.toInt64.toInt) >>> 64)).toUInt64

end Svm
