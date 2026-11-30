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

def be48 (n : Nat) : ByteArray :=
  ByteArray.mk ((Array.range 48).map fun i => UInt8.ofNat (n / 256 ^ (47 - i) % 256))

abbrev zeroBytes := Bytes.zeros

/-- Reverse each `chunk`-byte piece: conversion between the big- and
little-endian forms. -/
def swapChunks (b : ByteArray) (chunk : Nat) : ByteArray :=
  (List.range (b.size / chunk)).foldl (init := ByteArray.empty) fun acc i =>
    acc ++ ByteArray.mk (b.extract (chunk * i) (chunk * i + chunk)).data.reverse

def restZero (b : ByteArray) : Bool :=
  (b.get! 0).toNat &&& 0x3f == 0 && (b.extract 1 b.size).data.all (· == 0)

/-- An uncompressed `G1` point on the curve (not necessarily in the
subgroup); the compressed and sign flags must be clear.  The two curve
points with `x = 0`, `(0, ±2)`, are rejected: `blst_p1_deserialize` reports
them as not in the group even when the caller skips the subgroup check. -/
def g1Parse (b : ByteArray) : Option G1 :=
  let b0 := (b.get! 0).toNat
  if b0 &&& 0xa0 ≠ 0 then none
  else if b0 &&& 0x40 ≠ 0 then (if restZero b then some none else none)
  else
    let x := beNat (b.extract 0 48)
    let y := beNat (b.extract 48 96)
    if x ≥ p || y ≥ p || !g1OnCurve x y || x = 0 then none else some (some (x, y))

def g1Ser (pt : G1) : ByteArray :=
  match pt with
  | none => ByteArray.mk #[0x40] ++ zeroBytes 95
  | some (x, y) => be48 x ++ be48 y

def fp2Parse (b : ByteArray) (mask : Bool) : Option Fp2 :=
  let c1 := beNat (b.extract 0 48)
  let c1 := if mask then c1 % 2 ^ 381 else c1
  let c0 := beNat (b.extract 48 96)
  if c0 ≥ p || c1 ≥ p then none else some ⟨c0, c1⟩

def fp2Ser (a : Fp2) : ByteArray := be48 a.c1 ++ be48 a.c0

def g2Parse (b : ByteArray) : Option G2 :=
  let b0 := (b.get! 0).toNat
  if b0 &&& 0xa0 ≠ 0 then none
  else if b0 &&& 0x40 ≠ 0 then (if restZero b then some none else none)
  else do
    let x ← fp2Parse (b.extract 0 96) false
    let y ← fp2Parse (b.extract 96 192) false
    if g2OnCurve x y then some (some (x, y)) else none

def g2Ser (pt : G2) : ByteArray :=
  match pt with
  | none => ByteArray.mk #[0x40] ++ zeroBytes 191
  | some (x, y) => fp2Ser x ++ fp2Ser y

/-- A compressed `G1` point: `x` and the choice of root. -/
def g1Uncompress (b : ByteArray) : Option G1 :=
  let b0 := (b.get! 0).toNat
  if b0 &&& 0x80 = 0 then none
  else if b0 &&& 0x40 ≠ 0 then (if restZero b then some none else none)
  else do
    let x := beNat b % 2 ^ 381
    if x ≥ p then none
    let y ← fsqrt (fadd (fmul (fmul x x) x) g1B)
    let y := if fIsLargest y != (b0 &&& 0x20 ≠ 0) then fneg y else y
    some (some (x, y))

def g2Uncompress (b : ByteArray) : Option G2 :=
  let b0 := (b.get! 0).toNat
  if b0 &&& 0x80 = 0 then none
  else if b0 &&& 0x40 ≠ 0 then (if restZero b then some none else none)
  else do
    let x ← fp2Parse b true
    let y ← (((x.mul x).mul x).add g2B).sqrt
    let y := if y.isLargest != (b0 &&& 0x20 ≠ 0) then y.neg else y
    some (some (x, y))

/-- A point in the encoding of the given endianness. -/
def g1In (b : ByteArray) (be : Bool) : Option G1 := g1Parse (if be then b else swapChunks b 48)
def g2In (b : ByteArray) (be : Bool) : Option G2 := g2Parse (if be then b else swapChunks b 96)
def g1Out (pt : G1) (be : Bool) : ByteArray := if be then g1Ser pt else swapChunks (g1Ser pt) 48
def g2Out (pt : G2) (be : Bool) : ByteArray := if be then g2Ser pt else swapChunks (g2Ser pt) 96

/-- A point of the prime-order subgroup. -/
def g1InChecked (b : ByteArray) (be : Bool) : Option G1 :=
  (g1In b be).bind fun pt => if g1InSubgroup pt then some pt else none
def g2InChecked (b : ByteArray) (be : Bool) : Option G2 :=
  (g2In b be).bind fun pt => if g2InSubgroup pt then some pt else none

/-- A scalar below the group order. -/
def scalarIn (b : ByteArray) (be : Bool) : Option Nat :=
  let n := if be then beNat b else loadLE b 0 32
  if n < r then some n else none

/-- Firedancer `fd_bls12_381_g{1,2}_decompress_syscall`. -/
def g1Decompress (b : ByteArray) (be : Bool) : Option ByteArray := do
  let pt ← g1Uncompress (if be then b else swapChunks b 48)
  if !g1InSubgroup pt then none
  return g1Out pt be

def g2Decompress (b : ByteArray) (be : Bool) : Option ByteArray := do
  let pt ← g2Uncompress (if be then b else swapChunks b 96)
  if !g2InSubgroup pt then none
  return g2Out pt be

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
  let coeff (j : Nat) : Nat :=
    let c := f[2 * (j / 2 % 3) + j / 6]!
    if j % 2 = 0 then c.c0 else c.c1
  let parts := (List.range 12).map fun j => be48 (coeff j)
  return if be then parts.reverse.foldl (· ++ ·) ByteArray.empty
    else parts.foldl (fun acc x => acc ++ ByteArray.mk x.data.reverse) ByteArray.empty

end Svm.Crypto.Bls12381
