import Svm.Spec.Crypto.Ed25519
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
  a : Nat
  b : Nat
  /-- Group order. -/
  n : Nat
  gx : Nat
  gy : Nat

namespace Curve

abbrev Pt := Option (Nat × Nat)

def inv (c : Curve) (x : Nat) : Nat := powMod x (c.p - 2) c.p

def onCurve (c : Curve) (x y : Nat) : Bool :=
  y * y % c.p == (x * x % c.p * x + c.a * x + c.b) % c.p

def add (c : Curve) (P Q : Pt) : Pt :=
  match P, Q with
  | none, q => q
  | p, none => p
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 ∧ (y1 + y2) % c.p = 0 then none
    else
      let m :=
        if x1 = x2 then (3 * x1 * x1 + c.a) % c.p * c.inv (2 * y1 % c.p) % c.p
        else (y2 + c.p - y1) % c.p * c.inv ((x2 + c.p - x1) % c.p) % c.p
      let x3 := (m * m + 2 * c.p - x1 - x2) % c.p
      some (x3, (m * ((x1 + c.p - x3) % c.p) + c.p - y1) % c.p)

/-- `[k]P` by double-and-add over 256 bits. -/
def mul (c : Curve) (k : Nat) (P : Pt) : Pt := go 256 k P none
where
  go : Nat → Nat → Pt → Pt → Pt
    | 0, _, _, acc => acc
    | i + 1, k, P, acc => go i (k / 2) (c.add P P) (if k % 2 = 1 then c.add acc P else acc)

/-- The y coordinate for x with the given parity, if x is on the curve
(p ≡ 3 mod 4 for both curves here). -/
def liftX (c : Curve) (x : Nat) (odd : Bool) : Option Nat :=
  let rhs := (x * x % c.p * x + c.a * x + c.b) % c.p
  let y := powMod rhs ((c.p + 1) / 4) c.p
  if y * y % c.p ≠ rhs then none
  else some (if (y % 2 = 1) = odd then y else (c.p - y) % c.p)

end Curve

/-- Big-endian integer. -/
def beNat (b : ByteArray) : Nat := b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- 32-byte big-endian encoding. -/
def beBytes32 (n : Nat) : ByteArray :=
  ByteArray.mk ((Array.range 32).map fun i => UInt8.ofNat (n / 256 ^ (31 - i) % 256))

def secp256k1 : Curve :=
  { p := 2 ^ 256 - 2 ^ 32 - 977, a := 0, b := 7
    n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    gx := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    gy := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8 }

def secp256r1 : Curve :=
  { p := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1
    a := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 4
    b := 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
    n := 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
    gx := 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
    gy := 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 }

/-- Firedancer `fd_secp256k1_recover`: the public key (x ‖ y, big-endian)
that signed the 32-byte `hash` with the 64-byte signature (r ‖ s) and
recovery id. -/
def secp256k1Recover (hash sig : ByteArray) (recoveryId : Nat) : Option ByteArray :=
  let c := secp256k1
  let r := beNat (sig.extract 0 32)
  let s := beNat (sig.extract 32 64)
  if recoveryId > 3 || r = 0 || r ≥ c.n || s = 0 || s ≥ c.n then none
  else if recoveryId ≥ 2 && r ≥ c.p - c.n then none
  else
    let x := if recoveryId ≥ 2 then r + c.n else r
    match c.liftX x (recoveryId % 2 = 1) with
    | none => none
    | some y =>
      let z := beNat hash % c.n
      let rInv := powMod r (c.n - 2) c.n
      let u1 := (c.n - z * rInv % c.n) % c.n
      let u2 := s * rInv % c.n
      match c.add (c.mul u1 (some (c.gx, c.gy))) (c.mul u2 (some (x, y))) with
      | none => none
      | some (qx, qy) => some (beBytes32 qx ++ beBytes32 qy)

/-- Firedancer `fd_secp256r1_verify`: ECDSA over SHA-256 with a compressed
public key, rejecting high-S signatures. -/
def secp256r1Verify (msg sig pubkey : ByteArray) : Bool :=
  let c := secp256r1
  let r := beNat (sig.extract 0 32)
  let s := beNat (sig.extract 32 64)
  if sig.size ≠ 64 || pubkey.size ≠ 33 then false
  else if r = 0 || r ≥ c.n || s = 0 || s > (c.n - 1) / 2 then false
  else
    let tag := (pubkey.get! 0).toNat
    let x := beNat (pubkey.extract 1 33)
    if (tag ≠ 2 && tag ≠ 3) || x ≥ c.p then false
    else
      match c.liftX x (tag = 3) with
      | none => false
      | some y =>
        let z := beNat (Sha256.hash msg) % c.n
        let sInv := powMod s (c.n - 2) c.n
        match c.add (c.mul (z * sInv % c.n) (some (c.gx, c.gy)))
                    (c.mul (r * sInv % c.n) (some (x, y))) with
        | none => false
        | some (qx, _) => qx % c.n = r

end Svm.Crypto
