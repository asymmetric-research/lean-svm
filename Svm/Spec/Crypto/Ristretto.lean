import Svm.Spec.Crypto.Ed25519Sig

/-!
# Ristretto255 and Edwards point encodings

Ristretto255 (RFC 9496) is a prime-order group built on Curve25519: each
group element is a set of eight Edwards points, with one canonical 32-byte
encoding.  Firedancer: `src/ballet/ed25519/fd_ristretto255.c`,
`fd_curve25519.c` (`fd_ed25519_point_tobytes`).
-/

namespace Svm.Crypto.Ed25519

/-- Modular inverse (0 for 0). -/
def inv (x : Nat) : Nat := powMod x (p - 2) p

def isNegative (x : Nat) : Bool := x % p % 2 = 1
def absP (x : Nat) : Nat := if isNegative x then (p - x % p) % p else x % p
def negP (x : Nat) : Nat := (p - x % p) % p

/-- Firedancer `fd_ed25519_point_tobytes`: the y coordinate with the sign
of x in the top bit. -/
def compress (a : Point) : ByteArray :=
  let zi := inv a.z
  let x := a.x * zi % p
  let y := a.y * zi % p
  let n := y + (x % 2) * 2 ^ 255
  ByteArray.mk ((Array.range 32).map fun i => UInt8.ofNat (n / 256 ^ i % 256))

/-- A scalar is canonical if it is below the group order. -/
def scalarCanonical (b : ByteArray) : Bool := loadLE b 0 32 < L

/-- `1 / sqrt(a - d)` for the curve constants `a = -1` and `d`. -/
def invsqrtAMinusD : Nat :=
  54469307008909316920995813868745141605393597292927456921205312896311721017578

/-- RFC 9496 `SQRT_RATIO_M1`: whether `u / v` is a square, and the
non-negative square root of `u / v` or of `sqrt(-1) * u / v`. -/
def sqrtRatioM1 (u v : Nat) : Bool × Nat :=
  let v3 := v * v % p * v % p
  let v7 := v3 * v3 % p * v % p
  let r := u * v3 % p * powMod (u * v7 % p) ((p - 5) / 8) p % p
  let check := v * (r * r % p) % p
  let u := u % p
  let correct := check == u
  let flipped := check == negP u
  let flippedI := check == negP (u * sqrtM1 % p)
  let r := if flipped || flippedI then sqrtM1 * r % p else r
  (correct || flipped, absP r)

namespace Ristretto

/-- Equality with the Ristretto identity accepts more than just the
Edwards identity representative (RFC 9496, Ristretto255 equality). -/
def isIdentity (a : Point) : Bool := a.x == 0 || a.y == 0

/-- RFC 9496 decoding: only the canonical encoding of a group element is
accepted. -/
def decode (b : ByteArray) : Option Point :=
  let s := loadLE b 0 32
  if s ≥ p || s % 2 = 1 then none
  else
    let ss := s * s % p
    let u1 := (1 + p - ss) % p
    let u2 := (1 + ss) % p
    let u2Sqr := u2 * u2 % p
    let v := (negP (d * (u1 * u1 % p) % p) + p - u2Sqr) % p
    let (wasSquare, invsqrt) := sqrtRatioM1 1 (v * u2Sqr % p)
    let denX := invsqrt * u2 % p
    let denY := invsqrt * denX % p * v % p
    let x := absP (2 * s % p * denX % p)
    let y := u1 * denY % p
    let t := x * y % p
    if !wasSquare || isNegative t || y = 0 then none else some ⟨x, y, 1, t⟩

/-- RFC 9496 encoding. -/
def encode (a : Point) : ByteArray :=
  let u1 := (a.z + a.y) * (a.z + p - a.y) % p
  let u2 := a.x * a.y % p
  let (_, invsqrt) := sqrtRatioM1 1 (u1 * (u2 * u2 % p) % p)
  let den1 := invsqrt * u1 % p
  let den2 := invsqrt * u2 % p
  let zInv := den1 * den2 % p * a.t % p
  let ix := a.x * sqrtM1 % p
  let iy := a.y * sqrtM1 % p
  let enchanted := den1 * invsqrtAMinusD % p
  let rotate := isNegative (a.t * zInv % p)
  let x := if rotate then iy else a.x
  let y := if rotate then ix else a.y
  let denInv := if rotate then enchanted else den2
  let y := if isNegative (x * zInv % p) then negP y else y
  let s := absP (denInv * ((a.z + p - y) % p) % p)
  ByteArray.mk ((Array.range 32).map fun i => UInt8.ofNat (s / 256 ^ i % 256))

end Ristretto
end Svm.Crypto.Ed25519
