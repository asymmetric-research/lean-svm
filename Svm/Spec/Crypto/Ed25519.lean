import Svm.Spec.Crypto.Fp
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

namespace Svm.Crypto.Ed25519

def p : Nat := 2 ^ 255 - 19
instance : NeZero p := ⟨by decide⟩
abbrev Fe := Fp p

/-- Edwards curve constant d = −121665 / 121666. -/
def d : Fe := -121665 * (121666 : Fe)⁻¹

/-- Euler's criterion, including zero as a square. -/
def isSquare (x : Fe) : Bool := x == 0 || x ^ ((p - 1) / 2) == 1

def isOnCurve (b : ByteArray) : Bool :=
  let y := Fp.reduce p (loadLE b 0 32 % 2 ^ 255)
  let y2 := y * y
  isSquare ((y2 - 1) * (d * y2 + 1))

end Svm.Crypto.Ed25519
