import Svm.Spec.Crypto.Ecdsa

/-!
# secp256r1 for the curve syscalls

Models: Firedancer `fd_secp256r1_validate_syscall`,
`fd_secp256r1_decompress_syscall`, `fd_secp256r1_add_syscall`,
`fd_secp256r1_sub_syscall`, `fd_secp256r1_mul_syscall` and
`fd_secp256r1_msm_syscall` (`src/ballet/secp256r1/fd_secp256r1.c`).

The arithmetic is the affine group law of `Crypto.Curve` on `secp256r1`
(`Svm/Spec/Crypto/Ecdsa.lean`).  Encodings, in the byte order the curve id
selects (`be`):

* a point is 64 bytes, x then y, 32 bytes each; both coordinates must be
  below p and on the curve, except that 64 zero bytes are the point at
  infinity;
* a compressed point is 33 bytes: 2 or 3 (y even or odd), then x below p;
* a scalar is 32 bytes below the group order.

Every function returns `none` for an input that is not a valid encoding.
-/

namespace Svm.Crypto.Secp256r1

open Curve

/-- A 32-byte integer. -/
def natIn (b : ByteArray) (be : Bool) : Nat := if be then beNat b else loadLE b 0 32

/-- The 32-byte encoding of an integer below 2²⁵⁶. -/
def natOut (n : Nat) (be : Bool) : ByteArray :=
  if be then beBytes32 n else storeLE (ByteArray.mk (Array.replicate 32 0)) 0 n 32

/-- Firedancer `fd_secp256r1_affine_frombytes`. -/
def pointIn (b : ByteArray) (be : Bool) : Option Pt :=
  let x := natIn (b.extract 0 32) be
  let y := natIn (b.extract 32 64) be
  if x = 0 ∧ y = 0 then some none
  else if x ≥ secp256r1.p ∨ y ≥ secp256r1.p then none
  else if secp256r1.onCurve x y then some (some (x, y))
  else none

/-- Firedancer `fd_secp256r1_affine_tobytes`: infinity is 64 zero bytes. -/
def pointOut (P : Pt) (be : Bool) : ByteArray :=
  match P with
  | none => ByteArray.mk (Array.replicate 64 0)
  | some (x, y) => natOut x be ++ natOut y be

/-- Firedancer `fd_secp256r1_scalar_frombytes_syscall`. -/
def scalarIn (b : ByteArray) (be : Bool) : Option Nat :=
  let k := natIn b be
  if k < secp256r1.n then some k else none

def neg (P : Pt) : Pt := P.map fun (x, y) => (x, (secp256r1.p - y) % secp256r1.p)

def validate (a : ByteArray) (be : Bool) : Bool := (pointIn a be).isSome

/-- Firedancer `fd_secp256r1_decompress_syscall`. -/
def decompress (a : ByteArray) (be : Bool) : Option ByteArray := do
  let tag := (a.get! 0).toNat
  if tag ≠ 2 ∧ tag ≠ 3 then none
  let x := natIn (a.extract 1 33) be
  if x ≥ secp256r1.p then none
  let y ← secp256r1.liftX x (tag = 3)
  pure (pointOut (some (x, y)) be)

def add (a b : ByteArray) (be : Bool) : Option ByteArray := do
  pure (pointOut (secp256r1.add (← pointIn a be) (← pointIn b be)) be)

def sub (a b : ByteArray) (be : Bool) : Option ByteArray := do
  pure (pointOut (secp256r1.add (← pointIn a be) (neg (← pointIn b be))) be)

/-- `n·a`: the scalar is checked first. -/
def mul (n a : ByteArray) (be : Bool) : Option ByteArray := do
  let k ← scalarIn n be
  pure (pointOut (secp256r1.mul k (← pointIn a be)) be)

/-- `Σ nᵢ·aᵢ` over `cnt` scalars (32 bytes each) and points (64 bytes
each); the point at infinity for `cnt = 0`. -/
def msm (scalars points : ByteArray) (cnt : Nat) (be : Bool) : Option ByteArray := do
  let r ← (List.range cnt).foldlM (init := (none : Pt)) fun acc i => do
    let k ← scalarIn (scalars.extract (32 * i) (32 * i + 32)) be
    let P ← pointIn (points.extract (64 * i) (64 * i + 64)) be
    pure (secp256r1.add acc (secp256r1.mul k P))
  pure (pointOut r be)

end Svm.Crypto.Secp256r1
