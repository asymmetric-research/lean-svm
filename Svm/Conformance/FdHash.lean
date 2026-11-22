/-!
# `fd_hash`

Firedancer's 64-bit non-cryptographic hash (`src/util/fd_hash.c`), used by
solfuzz fixtures to summarise memory regions.  Test-side only.
-/

namespace Svm.Conformance

namespace FdHash

def c1 : UInt64 := 11400714785074694791
def c2 : UInt64 := 14029467366897019727
def c3 : UInt64 := 1609587929392839161
def c4 : UInt64 := 9650029242287828579
def c5 : UInt64 := 2870177450012600261

@[inline] def rotl (x : UInt64) (n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

@[inline] def load64 (b : ByteArray) (p : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:8] do
    v := v ||| ((b.get! (p + i)).toUInt64 <<< (8 * i).toUInt64)
  return v

@[inline] def load32 (b : ByteArray) (p : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:4] do
    v := v ||| ((b.get! (p + i)).toUInt64 <<< (8 * i).toUInt64)
  return v

end FdHash

open FdHash in
def fdHash (seed : UInt64) (b : ByteArray) : UInt64 := Id.run do
  let sz := b.size
  let mut p := 0
  let mut h : UInt64 := 0
  if sz < 32 then h := seed + c5
  else
    let mut w := seed + (c1 + c2)
    let mut x := seed + c2
    let mut y := seed
    let mut z := seed - c1
    while p + 32 ≤ sz do
      w := rotl (w + load64 b p * c2) 31 * c1
      x := rotl (x + load64 b (p + 8) * c2) 31 * c1
      y := rotl (y + load64 b (p + 16) * c2) 31 * c1
      z := rotl (z + load64 b (p + 24) * c2) 31 * c1
      p := p + 32
    h := rotl w 1 + rotl x 7 + rotl y 12 + rotl z 18
    for v in [w, x, y, z] do
      h := (h ^^^ (rotl (v * c2) 31 * c1)) * c1 + c4
  h := h + sz.toUInt64
  while p + 8 ≤ sz do
    h := rotl (h ^^^ (rotl (load64 b p * c2) 31 * c1)) 27 * c1 + c4
    p := p + 8
  if p + 4 ≤ sz then
    h := rotl (h ^^^ (load32 b p * c1)) 23 * c2 + c3
    p := p + 4
  while p < sz do
    h := rotl (h ^^^ ((b.get! p).toUInt64 * c5)) 11 * c1
    p := p + 1
  h := h ^^^ (h >>> 33)
  h := h * c2
  h := h ^^^ (h >>> 29)
  h := h * c3
  h := h ^^^ (h >>> 32)
  return h

/-- `fd_solfuzz_hash`: 0 for empty input. -/
def solfuzzHash (b : ByteArray) : UInt64 := if b.size = 0 then 0 else fdHash 0 b

end Svm.Conformance
