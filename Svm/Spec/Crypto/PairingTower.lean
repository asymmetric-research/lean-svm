import Svm.Spec.Crypto.Weierstrass

/-! Arithmetic shared by BN254 and BLS12-381: `Fp2 = Fp[i]/(i²+1)` and
`Fp12 = Fp2[w]/(w⁶-ξ)`. Both primes are 3 mod 4. -/
namespace Svm.Crypto.PairingTower

/-- Binary powering (double-and-add for points). Consume all the bits of `e`. -/
def ladder (op : α → α → α) (identity base : α) (e : Nat) : α := go base e identity
where
  go (b : α) (e : Nat) (acc : α) : α :=
    if e = 0 then acc
    else go (op b b) (e / 2) (if e % 2 = 1 then op acc b else acc)
  termination_by e
  decreasing_by omega

/-- The real and imaginary coefficients of `c0 + c1·i`. -/
structure Fp2 (p : Nat) where
  c0 : Fp p
  c1 : Fp p
  deriving BEq, DecidableEq

namespace Fp2

instance [NeZero p] : OfNat (Fp2 p) n := ⟨⟨OfNat.ofNat n, 0⟩⟩
instance [NeZero p] : Inhabited (Fp2 p) := ⟨0⟩
instance : Add (Fp2 p) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Sub (Fp2 p) := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
instance : Neg (Fp2 p) := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩
instance : Mul (Fp2 p) := ⟨fun a b =>
  ⟨a.c0 * b.c0 - a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0⟩⟩
instance [NeZero p] : NatPow (Fp2 p) := ⟨ladder (· * ·) 1⟩

def scale (a : Fp2 p) (k : Fp p) : Fp2 p := ⟨a.c0 * k, a.c1 * k⟩

private def norm (a : Fp2 p) : Fp p := a.c0 * a.c0 + a.c1 * a.c1

instance : Inv (Fp2 p) := ⟨fun a => (⟨a.c0, -a.c1⟩ : Fp2 p).scale a.norm⁻¹⟩

/-- For compressed points the imaginary part decides, unless it is zero. -/
def isLargest [NeZero p] (a : Fp2 p) : Bool :=
  (if a.c1 == 0 then a.c0 else a.c1).isLargest

/-- Square root in the quadratic extension for primes congruent to 3 modulo 4. -/
def sqrt [NeZero p] (a : Fp2 p) : Option (Fp2 p) :=
  if a.c1 == 0 then
    match a.c0.sqrt3Mod4 with
    | some x => some ⟨x, 0⟩
    | none => (-a.c0).sqrt3Mod4.map fun y => ⟨0, y⟩
  else do
    let alpha ← a.norm.sqrt3Mod4
    let half := (2 : Fp p)⁻¹
    let delta := (alpha + a.c0) * half
    let x ← delta.sqrt3Mod4 <|> (delta - alpha).sqrt3Mod4
    return ⟨x, a.c1 * x⁻¹ * half⟩
end Fp2

abbrev G1 (p : Nat) := Weierstrass.Point (Fp p)
abbrev G2 (p : Nat) := Weierstrass.Point (Fp2 p)

/-- Six coefficients in ascending powers of `w`. -/
abbrev Fp12 (p : Nat) := Array (Fp2 p)

variable {p : Nat} [NeZero p]

def fp12One : Fp12 p := #[1, 0, 0, 0, 0, 0]
def fp12Mul (xi : Fp2 p) (a b : Fp12 p) : Fp12 p :=
  let prod := (Array.range 11).map fun k =>
    (List.range 6).foldl (init := (0 : Fp2 p)) fun acc i =>
      if i ≤ k && k - i < 6 then acc + a[i]! * b[k - i]! else acc
  (Array.range 6).map fun k => if k < 5 then prod[k]! + prod[k + 6]! * xi else prod[k]!
def fp12Pow (xi : Fp2 p) (base : Fp12 p) (e : Nat) : Fp12 p := ladder (fp12Mul xi) fp12One base e

variable [BEq F] [OfNat F 0] [Add F] [Sub F] [Mul F] [Inv F] (curve : Weierstrass F)

def add : Weierstrass.Point F → Weierstrass.Point F → Weierstrass.Point F :=
  curve.add fun y v => y != v || y == 0

def mul (k : Nat) (pt : Weierstrass.Point F) := ladder (add curve) none pt k

/-- Miller starts with the point at the leading one of the positive scalar.
BN254 steps on G1 and BLS12-381 on the twist. Vertical line denominators
vanish under final exponentiation. -/
def miller (xi : Fp2 p) (n : Nat) (pt : F × F) (line : F → F → F → Fp12 p) : Fp12 p :=
  let product := fp12Mul xi
  let step (st : Fp12 p × Weierstrass.Point F) (i : Nat) :=
    let (f, t) := st
    let sq := product f f
    let (f, t) := match t with
      | none => (sq, none)
      | some (x, y) =>
        let l := curve.tangent x y
        (product sq (line l x y), if y == 0 then none else some (Weierstrass.nextPoint x y x l))
    if !n.testBit i then (f, t)
    else match t with
      | none => (f, some pt)
      | some (x, y) =>
        if x == pt.1 then (f, add curve t (some pt))
        else
          let l := Weierstrass.chord x y pt.1 pt.2
          (product f (line l x y), some (Weierstrass.nextPoint x y pt.1 l))
  ((List.range n.log2).reverse.foldl step (fp12One, some pt)).1

end Svm.Crypto.PairingTower
