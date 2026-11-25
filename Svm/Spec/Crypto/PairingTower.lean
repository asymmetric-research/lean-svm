import Svm.Spec.Crypto.Ed25519

/-! Arithmetic shared by BN254 and BLS12-381: `Fp`, `Fp2 = Fp[i]/(i²+1)`,
and `Fp12 = Fp2[w]/(w⁶-ξ)`. Both primes are 3 mod 4. -/
namespace Svm.Crypto.PairingTower

def fadd (p a b : Nat) := (a + b) % p
def fsub (p a b : Nat) := (a + p - b % p) % p
def fmul (p a b : Nat) := a * b % p
def fneg (p a : Nat) := (p - a % p) % p
def finv (p a : Nat) := powMod a (p - 2) p
def fsqrt (p a : Nat) : Option Nat :=
  let x := powMod a ((p + 1) / 4) p
  if x * x % p = a % p then some x else none
def fIsLargest (p a : Nat) : Bool := a > (p - 1) / 2

/-- The coefficients of `c0 + c1·i`, tagged by their base prime. -/
structure Fp2 (p : Nat) where
  c0 : Nat
  c1 : Nat
  deriving BEq, Inhabited

namespace Fp2
variable {p : Nat}

def zero : Fp2 p := ⟨0, 0⟩
def one : Fp2 p := ⟨1, 0⟩
def add (a b : Fp2 p) : Fp2 p := ⟨fadd p a.c0 b.c0, fadd p a.c1 b.c1⟩
def sub (a b : Fp2 p) : Fp2 p := ⟨fsub p a.c0 b.c0, fsub p a.c1 b.c1⟩
def neg (a : Fp2 p) : Fp2 p := ⟨fneg p a.c0, fneg p a.c1⟩
def mul (a b : Fp2 p) : Fp2 p :=
  ⟨fsub p (fmul p a.c0 b.c0) (fmul p a.c1 b.c1), fadd p (fmul p a.c0 b.c1) (fmul p a.c1 b.c0)⟩
def scale (a : Fp2 p) (k : Nat) : Fp2 p := ⟨fmul p a.c0 k, fmul p a.c1 k⟩
def inv (a : Fp2 p) : Fp2 p :=
  let n := finv p (fadd p (fmul p a.c0 a.c0) (fmul p a.c1 a.c1))
  ⟨fmul p a.c0 n, fmul p (fneg p a.c1) n⟩
def isZero (a : Fp2 p) : Bool := a == zero
/-- For compressed points the imaginary part decides, unless it is zero. -/
def isLargest (a : Fp2 p) : Bool := fIsLargest p (if a.c1 = 0 then a.c0 else a.c1)

def sqrt (a : Fp2 p) : Option (Fp2 p) :=
  if a.c1 = 0 then
    match fsqrt p a.c0 with
    | some x => some ⟨x, 0⟩
    | none => (fsqrt p (fneg p a.c0)).map fun y => ⟨0, y⟩
  else do
    let alpha ← fsqrt p (fadd p (fmul p a.c0 a.c0) (fmul p a.c1 a.c1))
    let half := finv p 2
    let delta := fmul p (fadd p alpha a.c0) half
    let x ← match fsqrt p delta with
      | some x => some x
      | none => fsqrt p (fsub p delta alpha)
    return ⟨x, fmul p (fmul p a.c1 (finv p x)) half⟩
end Fp2

/-- Binary powering (double-and-add for points). Consume all the bits of `e`. -/
def ladder (op : α → α → α) (identity base : α) (e : Nat) : α := go base e identity
where
  go (b : α) (e : Nat) (acc : α) : α :=
    if e = 0 then acc
    else go (op b b) (e / 2) (if e % 2 = 1 then op acc b else acc)
  termination_by e
  decreasing_by omega

/-- Coordinate arithmetic for the affine group law and Miller's line slopes. -/
structure AffineField (F : Type) where
  zero : F
  sub : F → F → F
  mul : F → F → F
  scale : F → Nat → F
  inv : F → F

def baseField (p : Nat) : AffineField Nat := ⟨0, fsub p, fmul p, fmul p, finv p⟩
def twistField (p : Nat) : AffineField (Fp2 p) := ⟨.zero, Fp2.sub, Fp2.mul, Fp2.scale, Fp2.inv⟩

namespace AffineField
variable (f : AffineField F)
private def tangent (x y : F) := f.mul (f.scale (f.mul x x) 3) (f.inv (f.scale y 2))
private def chord (x y u v : F) := f.mul (f.sub v y) (f.inv (f.sub u x))
private def nextPoint (x y u l : F) : F × F :=
  let x' := f.sub (f.sub (f.mul l l) x) u
  (x', f.sub (f.mul l (f.sub x x')) y)

/-- On `y² = x³ + B` the group law is independent of `B`. -/
def add [BEq F] : Option (F × F) → Option (F × F) → Option (F × F)
  | none, q | q, none => q
  | some (x, y), some (u, v) =>
    if x == u && (y != v || y == f.zero) then none
    else some (f.nextPoint x y u (if x == u then f.tangent x y else f.chord x y u v))
end AffineField

abbrev G1 := Option (Nat × Nat)
abbrev G2 (p : Nat) := Option (Fp2 p × Fp2 p)

def g1OnCurve (p b x y : Nat) : Bool := fmul p y y = fadd p (fmul p (fmul p x x) x) b
def g2OnCurve (b x y : Fp2 p) : Bool := y.mul y == ((x.mul x).mul x).add b
def g1Add (p : Nat) : G1 → G1 → G1 := (baseField p).add
def g2Add : G2 p → G2 p → G2 p := (twistField p).add
def g1Mul (p k : Nat) (pt : G1) := ladder (g1Add p) none pt k
def g2Mul (k : Nat) (pt : G2 p) := ladder g2Add none pt k

/-- Six coefficients in ascending powers of `w`. -/
abbrev Fp12 (p : Nat) := Array (Fp2 p)
def fp12One : Fp12 p := #[.one, .zero, .zero, .zero, .zero, .zero]
def fp12Mul (xi : Fp2 p) (a b : Fp12 p) : Fp12 p :=
  let prod := (Array.range 11).map fun k =>
    (List.range 6).foldl (init := Fp2.zero) fun acc i =>
      if i ≤ k && k - i < 6 then acc.add (a[i]!.mul b[k - i]!) else acc
  (Array.range 6).map fun k => if k < 5 then prod[k]!.add (prod[k + 6]!.mul xi) else prod[k]!
def fp12Pow (xi : Fp2 p) (base : Fp12 p) (e : Nat) : Fp12 p := ladder (fp12Mul xi) fp12One base e

/-- Miller starts with the point at the leading one of the positive scalar.
BN254 steps on G1 and BLS12-381 on the twist; `line` supplies the corresponding
evaluation in Fp12. Vertical line denominators vanish under final exponentiation. -/
def AffineField.miller [BEq F] (field : AffineField F) (xi : Fp2 p) (n : Nat) (pt : F × F)
    (line : F → F → F → Fp12 p) : Fp12 p :=
  let mul := fp12Mul xi
  let step (st : Fp12 p × Option (F × F)) (i : Nat) :=
    let (f, t) := st
    let sq := mul f f
    let (f, t) := match t with
      | none => (sq, none)
      | some (x, y) =>
        let l := field.tangent x y
        (mul sq (line l x y), if y == field.zero then none else some (field.nextPoint x y x l))
    if !n.testBit i then (f, t)
    else match t with
      | none => (f, some pt)
      | some (x, y) =>
        if x == pt.1 then (f, field.add t (some pt))
        else
          let l := field.chord x y pt.1 pt.2
          (mul f (line l x y), some (field.nextPoint x y pt.1 l))
  ((List.range n.log2).reverse.foldl step (fp12One, some pt)).1

end Svm.Crypto.PairingTower
