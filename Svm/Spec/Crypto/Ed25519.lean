import Svm.Spec.Sbpf.Memory

/-!
# Ed25519 point validity

Only what program-derived addresses need: whether 32 bytes decompress to a
point on the curve.  Models Firedancer `fd_ed25519_point_validate`
(`src/ballet/ed25519/fd_curve25519.c`); Agave / curve25519-dalek
`CompressedEdwardsY::decompress().is_some()`.

The encoding's top bit (the sign of x) is ignored and y is accepted
non-canonically, i.e. taken mod p.  A point exists iff
(y² − 1)/(d·y² + 1) is a square; the denominator is never zero, so this is
the same as (y² − 1)(d·y² + 1) being a square.
-/

namespace Svm.Crypto

/-- `b ^ e % m` by square-and-multiply (see `powMod_eq`). -/
def powMod (b e m : Nat) : Nat := go (b % m) e (1 % m)
where
  go (b e acc : Nat) : Nat :=
    if e = 0 then acc
    else go (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)
  termination_by e
  decreasing_by omega

namespace Ed25519

def p : Nat := 2 ^ 255 - 19

/-- Edwards curve constant d = −121665 / 121666. -/
def d : Nat := (p - 121665) * powMod 121666 (p - 2) p % p

/-- Euler's criterion; 0 counts as a square. -/
def isSquare (x : Nat) : Bool := x % p == 0 || powMod x ((p - 1) / 2) p == 1

def isOnCurve (b : ByteArray) : Bool :=
  let y := loadLE b 0 32 % 2 ^ 255 % p
  let y2 := y * y % p
  let u := (y2 + p - 1) % p
  let v := (d * y2 + 1) % p
  isSquare (u * v % p)

end Ed25519
end Svm.Crypto
