import Svm.Spec.Crypto.Fp

/-! Affine arithmetic on a short Weierstrass curve over either coordinate field. -/
namespace Svm.Crypto

/-- Binary powering (double-and-add for points). Consume all the bits of `e`. -/
def ladder (op : α → α → α) (identity base : α) (e : Nat) : α := go base e identity
where
  go (b : α) (e : Nat) (acc : α) : α :=
    if e = 0 then acc
    else go (op b b) (e / 2) (if e % 2 = 1 then op acc b else acc)
  termination_by e
  decreasing_by omega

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

variable [BEq F] [Neg F]

/-- Add two points on the curve. A vertical line meets it at infinity. -/
def add : Point F → Point F → Point F
  | none, q | q, none => q
  | some (x, y), some (u, v) =>
    if x == u then
      if y == -v then none else some (nextPoint x y u (c.tangent x y))
    else some (nextPoint x y u (chord x y u v))

/-- Scalar multiplication by double-and-add over all bits of `k`. -/
def mul (k : Nat) (pt : Point F) : Point F := ladder c.add none pt k

end Weierstrass
end Svm.Crypto
