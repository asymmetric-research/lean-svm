import Svm.Spec.Crypto.Bls12381
import Svm.Spec.Sbpf.Memory

/-!
# BLS12-381 point encodings

The Zcash serialization that `blst` implements, as used by Firedancer's
`fd_bls12_381_*_syscall` functions (`src/ballet/bls/fd_bls12_381.c`).
Coordinates are 48-byte big-endian numbers below `p`; a `G2` coordinate is
its imaginary part followed by its real part.  The three top bits of the
first byte are flags: compressed (0x80), infinity (0x40), and for
compressed points whether `y` is the lexicographically larger root (0x20).

The little-endian variants of the syscalls reverse each coordinate (48
bytes in `G1`, 96 in `G2`), flags included.
-/

namespace Svm.Crypto.Bls12381

/-- A field element: 48 bytes, big-endian. -/
def be48 : Nat → ByteArray := Bytes.be 48

/-- Reverse each `chunk`-byte piece: conversion between the big- and
little-endian forms. -/
def swapChunks (b : ByteArray) (chunk : Nat) : ByteArray :=
  (List.range (b.size / chunk)).foldl (init := ByteArray.empty) fun acc i =>
    acc ++ ByteArray.mk (b.extract (chunk * i) (chunk * i + chunk)).data.reverse

def restZero (b : ByteArray) : Bool :=
  (b.get! 0).toNat &&& 0x3f == 0 && (b.extract 1 b.size).data.all (· == 0)

private def fpParse (b : ByteArray) (mask : Bool) : Option (Fp p) :=
  let n := beNat b
  Fp.ofCanonical? p (if mask then n % 2 ^ 381 else n)

def fp2Parse (b : ByteArray) (mask : Bool) : Option Fp2 := do
  let c1 ← fpParse (b.extract 0 48) mask
  let c0 ← fpParse (b.extract 48 96) false
  return ⟨c0, c1⟩

def fp2Ser (a : Fp2) : ByteArray := be48 a.c1.val ++ be48 a.c0.val

private def g1Encoding : Weierstrass.Encoding (Fp p) :=
  ⟨48, fpParse, fun x => be48 x.val, g1Curve, Fp.sqrt3Mod4, Fp.isLargest⟩

private def g2Encoding : Weierstrass.Encoding Fp2 :=
  ⟨96, fp2Parse, fp2Ser, g2Curve, PairingTower.Fp2.sqrt, PairingTower.Fp2.isLargest⟩

private def parse [Add F] [Mul F] [BEq F] (enc : Weierstrass.Encoding F)
    (b : ByteArray) : Option (Weierstrass.Point F) := do
  let flags := (b.get! 0).toNat
  if flags &&& 0xa0 ≠ 0 then none
  if flags &&& 0x40 ≠ 0 then
    guard (restZero b)
    return none
  let x ← enc.read (b.extract 0 enc.width) false
  let y ← enc.read (b.extract enc.width (2 * enc.width)) false
  guard (enc.curve.onCurve x y)
  return some (x, y)

/-- `blst_p1_deserialize` rejects the two affine G1 points with x = 0
even when the caller skips the subgroup check. -/
def g1Parse (b : ByteArray) : Option G1 := do
  let pt ← parse g1Encoding b
  guard (!pt.any fun (x, _) => x == 0)
  return pt

def g2Parse := parse g2Encoding

private def serialize (enc : Weierstrass.Encoding F) : Weierstrass.Point F → ByteArray
  | none => ByteArray.mk #[0x40] ++ Bytes.zeros (2 * enc.width - 1)
  | some (x, y) => enc.write x ++ enc.write y

def g1Ser := serialize g1Encoding
def g2Ser := serialize g2Encoding

private def uncompress [Add F] [Mul F] [Neg F] (enc : Weierstrass.Encoding F)
    (b : ByteArray) : Option (Weierstrass.Point F) := do
  let flags := (b.get! 0).toNat
  if flags &&& 0x80 = 0 then none
  if flags &&& 0x40 ≠ 0 then
    guard (restZero b)
    return none
  let x ← enc.read b true
  let y ← enc.liftX x (flags &&& 0x20 ≠ 0)
  return some (x, y)

def g1Uncompress := uncompress g1Encoding
def g2Uncompress := uncompress g2Encoding

/-- The same coordinate reversal converts in both directions. -/
private def byteOrder (enc : Weierstrass.Encoding F) (b : ByteArray) (be : Bool) : ByteArray :=
  if be then b else swapChunks b enc.width

def g1In (b : ByteArray) (be : Bool) : Option G1 := g1Parse (byteOrder g1Encoding b be)
def g2In (b : ByteArray) (be : Bool) : Option G2 := g2Parse (byteOrder g2Encoding b be)
def g1Out (pt : G1) (be : Bool) : ByteArray := byteOrder g1Encoding (g1Ser pt) be
def g2Out (pt : G2) (be : Bool) : ByteArray := byteOrder g2Encoding (g2Ser pt) be

/-- A point of the prime-order subgroup. -/
def g1InChecked (b : ByteArray) (be : Bool) : Option G1 := (g1In b be).filter g1InSubgroup
def g2InChecked (b : ByteArray) (be : Bool) : Option G2 := (g2In b be).filter g2InSubgroup

/-- A scalar below the group order. -/
def scalarIn (b : ByteArray) (be : Bool) : Option Nat :=
  let n := Bytes.decodeNat be b
  if n < r then some n else none

/-- Firedancer `fd_bls12_381_g{1,2}_decompress_syscall`. -/
private def decompress [Add F] [Mul F] [Neg F] (enc : Weierstrass.Encoding F)
    (inSubgroup : Weierstrass.Point F → Bool) (b : ByteArray) (be : Bool) : Option ByteArray := do
  let pt ← uncompress enc (byteOrder enc b be)
  guard (inSubgroup pt)
  return byteOrder enc (serialize enc pt) be

def g1Decompress := decompress g1Encoding g1InSubgroup
def g2Decompress := decompress g2Encoding g2InSubgroup

/-- Most pairs one pairing call takes. -/
def pairingBatchMax : Nat := 8

/-- Firedancer `fd_bls12_381_pairing_syscall`: the product of the pairings
as 12 base field coefficients, in `blst`'s tower order
(`Fp12 = Fp6[w]/(w² - v)`, `Fp6 = Fp2[v]/(v³ - ξ)`); reversed and
big-endian in the big-endian form. -/
def pairingMap (g1s g2s : ByteArray) (n : Nat) (be : Bool) : Option ByteArray := do
  if n > pairingBatchMax then none
  let pairs ← (List.range n).mapM fun j => do
    let a ← g1InChecked (g1s.extract (96 * j) (96 * j + 96)) be
    let b ← g2InChecked (g2s.extract (192 * j) (192 * j + 192)) be
    pure (a, b)
  let live := pairs.filterMap fun (a, b) => do pure (← a, ← b)
  let f := pairingProduct live
  let coeff (j : Fin 12) : Fp p :=
    let c := f[2 * (j.val / 2 % 3) + j.val / 6]
    if j.val % 2 = 0 then c.c0 else c.c1
  let parts := (List.finRange 12).map fun j => be48 (coeff j).val
  return if be then parts.reverse.foldl (· ++ ·) ByteArray.empty
    else parts.foldl (fun acc x => acc ++ ByteArray.mk x.data.reverse) ByteArray.empty

end Svm.Crypto.Bls12381
