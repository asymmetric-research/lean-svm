import Svm.Spec.Crypto.Ed25519
import Svm.Spec.Crypto.Sha512

/-!
# Ed25519 signature verification

Models: Firedancer `fd_ed25519_verify` (`src/ballet/ed25519/fd_ed25519_user.c`).
SIMD-0152 specifies Dalek strict verification for the precompile. One
implementation detail differs: Firedancer compares the resulting points,
whereas Dalek compares the compressed R bytes. This definition follows
Firedancer; `Wire.verifySignature` separately checks the packet's R encoding.

A signature (R, S) on message M under public key A is accepted iff

* S is a canonical scalar (S < L);
* A and R decode to curve points (y is taken mod p; non-canonical
  encodings are accepted) and neither has small order;
* [S]B = R + [k]A, where k = SHA-512(R ‖ A ‖ M) mod L, compared as points.

Points are in extended coordinates (X : Y : Z : T) with x = X/Z, y = Y/Z,
xy = T/Z, over the integers mod p.
-/

namespace Svm.Crypto.Ed25519

/-- Order of the prime-order subgroup. -/
def L : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

structure Point where
  x : Nat
  y : Nat
  z : Nat
  t : Nat

def Point.identity : Point := ⟨0, 1, 1, 0⟩

/-- Unified addition on the twisted Edwards curve −x² + y² = 1 + d·x²·y². -/
def Point.add (a b : Point) : Point :=
  let A := (a.y + p - a.x) * (b.y + p - b.x) % p
  let B := (a.y + a.x) * (b.y + b.x) % p
  let C := 2 * d % p * a.t % p * b.t % p
  let D := 2 * a.z * b.z % p
  let E := (B + p - A) % p
  let F := (D + p - C) % p
  let G := (D + C) % p
  let H := (B + A) % p
  ⟨E * F % p, G * H % p, F * G % p, E * H % p⟩

def Point.neg (a : Point) : Point := ⟨(p - a.x) % p, a.y, a.z, (p - a.t) % p⟩

/-- Same point (projective equality). -/
def Point.eq (a b : Point) : Bool :=
  a.x * b.z % p == b.x * a.z % p && a.y * b.z % p == b.y * a.z % p

/-- `[k]P` by double-and-add over the low `bits` bits of `k`. -/
def Point.mul (k : Nat) (P : Point) (bits : Nat := 256) : Point :=
  go bits k P Point.identity
where
  go : Nat → Nat → Point → Point → Point
    | 0, _, _, acc => acc
    | n + 1, k, P, acc => go n (k / 2) (P.add P) (if k % 2 = 1 then acc.add P else acc)

/-- A square root of −1 mod p. -/
def sqrtM1 : Nat := powMod 2 ((p - 1) / 4) p

/-- Decode a compressed point: y in the low 255 bits (taken mod p), the
sign of x in the top bit.  `none` if no x exists. -/
def decompress (b : ByteArray) : Option Point :=
  let n := loadLE b 0 32
  let y := n % 2 ^ 255 % p
  let sign := n / 2 ^ 255
  let y2 := y * y % p
  let u := (y2 + p - 1) % p
  let v := (d * y2 + 1) % p
  let x2 := u * powMod v (p - 2) p % p
  let x := powMod x2 ((p + 3) / 8) p
  let x := if x * x % p = x2 then x else x * sqrtM1 % p
  if x * x % p ≠ x2 then none
  else
    let x := if x % 2 = sign then x else (p - x) % p
    some ⟨x, y, 1, x * y % p⟩

/-- The base point: y = 4/5, x even. -/
def base : Point :=
  (decompress (storeLE (ByteArray.mk (Array.replicate 32 0)) 0
    (4 * powMod 5 (p - 2) p % p) 32)).getD Point.identity

/-- The point's order divides 8. -/
def Point.isSmallOrder (a : Point) : Bool := (Point.mul 8 a 4).eq Point.identity

/-- Firedancer `fd_ed25519_verify`. -/
def verify (msg sig pubkey : ByteArray) : Bool :=
  let s := loadLE sig 32 32
  if sig.size ≠ 64 || pubkey.size ≠ 32 || s ≥ L then false
  else
    match decompress pubkey, decompress (sig.extract 0 32) with
    | some A, some R =>
      if A.isSmallOrder || R.isSmallOrder then false
      else
        let k := loadLE (Sha512.hash (sig.extract 0 32 ++ pubkey ++ msg)) 0 64 % L
        ((Point.mul s base).add (Point.mul k A.neg)).eq R
    | _, _ => false

end Svm.Crypto.Ed25519
