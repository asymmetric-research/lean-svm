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
  x : Fe
  y : Fe
  z : Fe
  t : Fe

def Point.identity : Point := ⟨0, 1, 1, 0⟩

/-- Unified addition on the twisted Edwards curve −x² + y² = 1 + d·x²·y². -/
def Point.add (a b : Point) : Point :=
  let A := (a.y - a.x) * (b.y - b.x)
  let B := (a.y + a.x) * (b.y + b.x)
  let C := 2 * d * a.t * b.t
  let D := (a.z + a.z) * b.z
  let E := B - A
  let F := D - C
  let G := D + C
  let H := B + A
  ⟨E * F, G * H, F * G, E * H⟩

def Point.neg (a : Point) : Point := ⟨-a.x, a.y, a.z, -a.t⟩

/-- Same point (projective equality). -/
def Point.eq (a b : Point) : Bool :=
  a.x * b.z == b.x * a.z && a.y * b.z == b.y * a.z

/-- `[k]P` by double-and-add over the low `bits` bits of `k`. -/
def Point.mul (k : Nat) (P : Point) (bits : Nat := 256) : Point :=
  go bits k P Point.identity
where
  go : Nat → Nat → Point → Point → Point
    | 0, _, _, acc => acc
    | n + 1, k, P, acc => go n (k / 2) (P.add P) (if k % 2 = 1 then acc.add P else acc)

/-- A square root of −1 mod p. -/
def sqrtM1 : Fe := 2 ^ ((p - 1) / 4)

/-- Decode a compressed point: y in the low 255 bits (taken mod p), the
sign of x in the top bit.  `none` if no x exists. -/
def decompress (b : ByteArray) : Option Point :=
  let n := loadLE b 0 32
  let y := Fp.reduce p (n % 2 ^ 255)
  let sign := n / 2 ^ 255
  let y2 := y * y
  let u := y2 - 1
  let v := d * y2 + 1
  let x2 := u * v⁻¹
  let x := x2 ^ ((p + 3) / 8)
  let x := if x * x = x2 then x else x * sqrtM1
  if x * x ≠ x2 then none
  else
    let x := if x.val % 2 = sign then x else -x
    some ⟨x, y, 1, x * y⟩

/-- The base point: y = 4/5, x even. -/
def base : Point :=
  (decompress (Bytes.le 32 (4 * (5 : Fe)⁻¹).val)).getD Point.identity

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
