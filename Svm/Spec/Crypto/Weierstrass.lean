import Svm.Spec.Crypto.Fp

/-! Affine arithmetic on a short Weierstrass curve over either coordinate field. -/
namespace Svm.Crypto

/-- The coefficients of `y² = x³ + a·x + b`. -/
structure Weierstrass (F : Type) where
  a : F
  b : F

namespace Weierstrass
abbrev Point (F : Type) := Option (F × F)

variable [Add F] [Mul F] (c : Weierstrass F)

def rhs (x : F) : F := (x * x + c.a) * x + c.b

def onCurve [BEq F] (x y : F) : Bool := y * y == c.rhs x

/-- Recover y using the square root and sign convention of the encoding. -/
def liftX [Neg F] (sqrt : F → Option F) (sign : F → Bool) (x : F) (want : Bool) : Option F := do
  let y ← sqrt (c.rhs x)
  return if sign y == want then y else -y

/-- The coordinate codec and root convention of a compressed point format.
`read` masks the format's flag bits when its second argument is true. -/
structure Encoding (F : Type) where
  width : Nat
  read : ByteArray → Bool → Option F
  write : F → ByteArray
  curve : Weierstrass F
  sqrt : F → Option F
  sign : F → Bool

def Encoding.liftX [Neg F] (enc : Encoding F) (x : F) (sign : Bool) : Option F :=
  enc.curve.liftX enc.sqrt enc.sign x sign

variable [Sub F] [Inv F]

def tangent (x y : F) : F :=
  let xx := x * x
  (xx + xx + xx + c.a) * (y + y)⁻¹

def chord (x y u v : F) : F := (v - y) * (u - x)⁻¹

def nextPoint (x y u slope : F) : F × F :=
  let x' := slope * slope - x - u
  (x', slope * (x - x') - y)

/-- At equal x, the caller's vertical-line test also specifies how its
arithmetic treats coordinate pairs supplied off the curve. -/
def add [BEq F] (vertical : F → F → Bool) : Point F → Point F → Point F
  | none, q | q, none => q
  | some (x, y), some (u, v) =>
    if x == u then
      if vertical y v then none else some (nextPoint x y u (c.tangent x y))
    else some (nextPoint x y u (chord x y u v))

end Weierstrass
end Svm.Crypto
