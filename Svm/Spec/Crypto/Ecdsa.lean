import Svm.Spec.Crypto.Weierstrass
import Svm.Spec.Crypto.Sha256

/-!
# ECDSA on secp256k1 and secp256r1

Models: Firedancer `fd_secp256k1_recover` (`src/ballet/secp256k1`),
`fd_secp256r1_verify` (`src/ballet/secp256r1`).
Agave: libsecp256k1 `secp256k1_ecdsa_recover` (precompile and syscall),
OpenSSL / `p256` verification with the low-S rule (precompile).

Curves y² = x³ + a·x + b over a prime field, points in affine coordinates
with `none` as the point at infinity.  Field inversion is by Fermat, so the
arithmetic is slow but short and obviously terminating.
-/

namespace Svm.Crypto

structure Curve where
  p : Nat
  /-- Group order. -/
  n : Nat
  equation : Weierstrass (Fp p)
  gx : Fp p
  gy : Fp p

namespace Curve

abbrev Pt (c : Curve) := Weierstrass.Point (Fp c.p)

def add (c : Curve) : c.Pt → c.Pt → c.Pt :=
  c.equation.add fun y v => y == -v

/-- `[k]P` by double-and-add over 256 bits. -/
def mul (c : Curve) (k : Nat) (P : c.Pt) : c.Pt := go 256 k P none
where
  go : Nat → Nat → c.Pt → c.Pt → c.Pt
    | 0, _, _, acc => acc
    | i + 1, k, P, acc => go i (k / 2) (c.add P P) (if k % 2 = 1 then c.add acc P else acc)

/-- The y coordinate for x with the given parity, if x is on the curve
(p ≡ 3 mod 4 for both curves here). -/
def liftX (c : Curve) (x : Fp c.p) (odd : Bool) : Option (Fp c.p) :=
  c.equation.liftX Fp.sqrt3Mod4 (fun y => y.val % 2 == 1) x odd

end Curve

def secp256k1 : Curve :=
  { p := 2 ^ 256 - 2 ^ 32 - 977
    equation := ⟨0, 7⟩
    n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    gx := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    gy := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8 }

def secp256r1 : Curve :=
  { p := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1
    equation := ⟨-3, 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B⟩
    n := 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
    gx := 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
    gy := 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 }

instance : NeZero secp256k1.p := ⟨by decide⟩
instance : NeZero secp256k1.n := ⟨by decide⟩
instance : NeZero secp256r1.p := ⟨by decide⟩
instance : NeZero secp256r1.n := ⟨by decide⟩

/-- Firedancer `fd_secp256k1_recover`: the public key (x ‖ y, big-endian)
that signed the 32-byte `hash` with the 64-byte signature (r ‖ s) and
recovery id. -/
def secp256k1Recover (hash sig : ByteArray) (recoveryId : Nat) : Option ByteArray := do
  let c := secp256k1
  let r ← Fp.ofCanonical? c.n (beNat (sig.extract 0 32))
  let s ← Fp.ofCanonical? c.n (beNat (sig.extract 32 64))
  if recoveryId > 3 || r == 0 || s == 0 then none
  let x ← Fp.ofCanonical? c.p (if recoveryId ≥ 2 then r.val + c.n else r.val)
  let y ← c.liftX x (recoveryId % 2 = 1)
  let z := Fp.reduce c.n (beNat hash)
  let rInv := r⁻¹
  let u1 := -(z * rInv)
  let u2 := s * rInv
  let (qx, qy) ← c.add (c.mul u1.val (some (c.gx, c.gy))) (c.mul u2.val (some (x, y)))
  return Bytes.be 32 qx.val ++ Bytes.be 32 qy.val

/-- Firedancer `fd_secp256r1_verify`: ECDSA over SHA-256 with a compressed
public key, rejecting high-S signatures. -/
def secp256r1Verify (msg sig pubkey : ByteArray) : Bool := Id.run do
  let c := secp256r1
  if sig.size ≠ 64 || pubkey.size ≠ 33 then return false
  let some r := Fp.ofCanonical? c.n (beNat (sig.extract 0 32)) | return false
  let some s := Fp.ofCanonical? c.n (beNat (sig.extract 32 64)) | return false
  if r == 0 || s == 0 || s.val > (c.n - 1) / 2 then return false
  let tag := (pubkey.get! 0).toNat
  if tag ≠ 2 && tag ≠ 3 then return false
  let some x := Fp.ofCanonical? c.p (beNat (pubkey.extract 1 33)) | return false
  let some y := c.liftX x (tag = 3) | return false
  let z := Fp.reduce c.n (beNat (Sha256.hash msg))
  let sInv := s⁻¹
  let some (qx, _) := c.add (c.mul (z * sInv).val (some (c.gx, c.gy)))
                            (c.mul (r * sInv).val (some (x, y))) | return false
  return Fp.reduce c.n qx.val == r

end Svm.Crypto
