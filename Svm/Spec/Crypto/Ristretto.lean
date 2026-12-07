import Svm.Spec.Crypto.Ed25519Sig

/-!
# Ristretto255 and Edwards point encodings

Ristretto255 (RFC 9496) is a prime-order group built on Curve25519: each
group element is a set of eight Edwards points, with one canonical 32-byte
encoding.  Firedancer: `src/ballet/ed25519/fd_ristretto255.c`,
`fd_curve25519.c` (`fd_ed25519_point_tobytes`).
-/

namespace Svm.Crypto.Ed25519

def isNegative (x : Fe) : Bool := x.val % 2 = 1
def absP (x : Fe) : Fe := if isNegative x then -x else x

/-- Firedancer `fd_ed25519_point_tobytes`: the y coordinate with the sign
of x in the top bit. -/
def compress (a : Point) : ByteArray :=
  let zi := a.z⁻¹
  let x := a.x * zi
  let y := a.y * zi
  let n := y.val + (x.val % 2) * 2 ^ 255
  Bytes.le 32 n

/-- A scalar is canonical if it is below the group order. -/
def scalarCanonical (b : ByteArray) : Bool := loadLE b 0 32 < L

/-- `1 / sqrt(a - d)` for the curve constants `a = -1` and `d`. -/
def invsqrtAMinusD : Fe :=
  54469307008909316920995813868745141605393597292927456921205312896311721017578

/-- RFC 9496 `SQRT_RATIO_M1`: whether `u / v` is a square, and the
non-negative square root of `u / v` or of `sqrt(-1) * u / v`. -/
def sqrtRatioM1 (u v : Fe) : Bool × Fe :=
  let v3 := v * v * v
  let v7 := v3 * v3 * v
  let r := u * v3 * (u * v7) ^ ((p - 5) / 8)
  let check := v * (r * r)
  let correct := check == u
  let flipped := check == -u
  let flippedI := check == -(u * sqrtM1)
  let r := if flipped || flippedI then sqrtM1 * r else r
  (correct || flipped, absP r)

namespace Ristretto

/-- Equality with the Ristretto identity accepts more than just the
Edwards identity representative (RFC 9496, Ristretto255 equality). -/
def isIdentity (a : Point) : Bool := a.x == 0 || a.y == 0

/-- RFC 9496 decoding: only the canonical encoding of a group element is
accepted. -/
def decode (b : ByteArray) : Option Point := do
  let s ← Fp.ofCanonical? p (loadLE b 0 32)
  if isNegative s then none
  let ss := s * s
  let u1 := 1 - ss
  let u2 := 1 + ss
  let u2Sqr := u2 * u2
  let v := -(d * (u1 * u1)) - u2Sqr
  let (wasSquare, invsqrt) := sqrtRatioM1 1 (v * u2Sqr)
  let denX := invsqrt * u2
  let denY := invsqrt * denX * v
  let x := absP (2 * s * denX)
  let y := u1 * denY
  let t := x * y
  if !wasSquare || isNegative t || y = 0 then none else some ⟨x, y, 1, t⟩

/-- RFC 9496 encoding. -/
def encode (a : Point) : ByteArray :=
  let u1 := (a.z + a.y) * (a.z - a.y)
  let u2 := a.x * a.y
  let (_, invsqrt) := sqrtRatioM1 1 (u1 * (u2 * u2))
  let den1 := invsqrt * u1
  let den2 := invsqrt * u2
  let zInv := den1 * den2 * a.t
  let ix := a.x * sqrtM1
  let iy := a.y * sqrtM1
  let enchanted := den1 * invsqrtAMinusD
  let rotate := isNegative (a.t * zInv)
  let x := if rotate then iy else a.x
  let y := if rotate then ix else a.y
  let denInv := if rotate then enchanted else den2
  let y := if isNegative (x * zInv) then -y else y
  let s := absP (denInv * (a.z - y))
  Bytes.le 32 s.val

end Ristretto
end Svm.Crypto.Ed25519
