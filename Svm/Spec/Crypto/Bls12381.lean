import Svm.Spec.Crypto.Ed25519

/-!
# BLS12-381

`G1` is the order-`r` subgroup of `y² = x³ + 4` over `Fp`, `G2` that of the
twist `y² = x³ + 4(1+i)` over `Fp2 = Fp[i]/(i² + 1)`.  Firedancer:
`src/ballet/bls/fd_bls12_381.c`, which wraps the `blst` library.  Agave:
`solana-bls12-381` (`blstrs`).

Written for clarity: affine coordinates, field elements as natural
numbers, `Fp12` as polynomials of degree below 6 in `w` over `Fp2` with
`w⁶ = 1 + i`.  The pairing is the optimal ate pairing
`f_{|x|,Q}(P)` conjugated (the curve parameter `x` is negative) and raised
to `3 (p¹² - 1) / r`, the power `blst` computes.
-/

namespace Svm.Crypto.Bls12381

def p : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
/-- The group order. -/
def r : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
/-- Absolute value of the curve parameter. -/
def xAbs : Nat := 0xd201000000010000

def fadd (a b : Nat) : Nat := (a + b) % p
def fsub (a b : Nat) : Nat := (a + p - b % p) % p
def fmul (a b : Nat) : Nat := a * b % p
def fneg (a : Nat) : Nat := (p - a % p) % p
def finv (a : Nat) : Nat := powMod a (p - 2) p

def fsqrt (a : Nat) : Option Nat :=
  let x := powMod a ((p + 1) / 4) p
  if x * x % p = a % p then some x else none

/-- Lexicographically larger than its negation. -/
def fIsLargest (a : Nat) : Bool := a > (p - 1) / 2

structure Fp2 where
  c0 : Nat
  c1 : Nat
  deriving BEq, Inhabited

namespace Fp2
def zero : Fp2 := ⟨0, 0⟩
def one : Fp2 := ⟨1, 0⟩
def add (a b : Fp2) : Fp2 := ⟨fadd a.c0 b.c0, fadd a.c1 b.c1⟩
def sub (a b : Fp2) : Fp2 := ⟨fsub a.c0 b.c0, fsub a.c1 b.c1⟩
def neg (a : Fp2) : Fp2 := ⟨fneg a.c0, fneg a.c1⟩
def mul (a b : Fp2) : Fp2 :=
  ⟨fsub (fmul a.c0 b.c0) (fmul a.c1 b.c1), fadd (fmul a.c0 b.c1) (fmul a.c1 b.c0)⟩
def scale (a : Fp2) (k : Nat) : Fp2 := ⟨fmul a.c0 k, fmul a.c1 k⟩
def inv (a : Fp2) : Fp2 :=
  let n := finv (fadd (fmul a.c0 a.c0) (fmul a.c1 a.c1))
  ⟨fmul a.c0 n, fmul (fneg a.c1) n⟩
def isZero (a : Fp2) : Bool := a.c0 = 0 && a.c1 = 0

/-- Lexicographically larger than its negation: the imaginary part
decides, unless it is zero. -/
def isLargest (a : Fp2) : Bool := if a.c1 = 0 then fIsLargest a.c0 else fIsLargest a.c1

/-- A square root, if one exists. -/
def sqrt (a : Fp2) : Option Fp2 :=
  if a.c1 = 0 then
    match fsqrt a.c0 with
    | some x => some ⟨x, 0⟩
    | none => (fsqrt (fneg a.c0)).map fun y => ⟨0, y⟩
  else do
    let alpha ← fsqrt (fadd (fmul a.c0 a.c0) (fmul a.c1 a.c1))
    let half := finv 2
    let delta := fmul (fadd alpha a.c0) half
    let x ← match fsqrt delta with
      | some x => some x
      | none => fsqrt (fsub delta alpha)
    some ⟨x, fmul (fmul a.c1 (finv x)) half⟩
end Fp2

/-- `ξ = 1 + i`. -/
def xi : Fp2 := ⟨1, 1⟩

abbrev G1 := Option (Nat × Nat)
abbrev G2 := Option (Fp2 × Fp2)

def g1B : Nat := 4
def g2B : Fp2 := ⟨4, 4⟩

def g1OnCurve (x y : Nat) : Bool := fmul y y = fadd (fmul (fmul x x) x) g1B
def g2OnCurve (x y : Fp2) : Bool := y.mul y == ((x.mul x).mul x).add g2B

def g1Add (a b : G1) : G1 :=
  match a, b with
  | none, q => q
  | q, none => q
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 && y1 ≠ y2 then none
    else if x1 = x2 && y1 = 0 then none
    else
      let l := if x1 = x2 then fmul (fmul 3 (fmul x1 x1)) (finv (fmul 2 y1))
        else fmul (fsub y2 y1) (finv (fsub x2 x1))
      let x3 := fsub (fsub (fmul l l) x1) x2
      some (x3, fsub (fmul l (fsub x1 x3)) y1)

def g1Neg (a : G1) : G1 := a.map fun (x, y) => (x, fneg y)

def g2Add (a b : G2) : G2 :=
  match a, b with
  | none, q => q
  | q, none => q
  | some (x1, y1), some (x2, y2) =>
    if x1 == x2 && !(y1 == y2) then none
    else if x1 == x2 && y1.isZero then none
    else
      let l := if x1 == x2 then ((x1.mul x1).scale 3).mul (y1.scale 2).inv
        else (y2.sub y1).mul (x2.sub x1).inv
      let x3 := ((l.mul l).sub x1).sub x2
      some (x3, (l.mul (x1.sub x3)).sub y1)

def g2Neg (a : G2) : G2 := a.map fun (x, y) => (x, y.neg)

def g1Mul (k : Nat) (pt : G1) (bits : Nat := 256) : G1 := go bits k pt none
where
  go : Nat → Nat → G1 → G1 → G1
    | 0, _, _, acc => acc
    | n + 1, k, q, acc => go n (k / 2) (g1Add q q) (if k % 2 = 1 then g1Add acc q else acc)

def g2Mul (k : Nat) (pt : G2) (bits : Nat := 256) : G2 := go bits k pt none
where
  go : Nat → Nat → G2 → G2 → G2
    | 0, _, _, acc => acc
    | n + 1, k, q, acc => go n (k / 2) (g2Add q q) (if k % 2 = 1 then g2Add acc q else acc)

def g1InSubgroup (pt : G1) : Bool := (g1Mul r pt).isNone
def g2InSubgroup (pt : G2) : Bool := (g2Mul r pt).isNone

/-! ## Fp12 and the pairing -/

/-- Six coefficients over `Fp2`, in powers of `w`, with `w⁶ = ξ`. -/
abbrev Fp12 := Array Fp2

def fp12One : Fp12 := #[Fp2.one, Fp2.zero, Fp2.zero, Fp2.zero, Fp2.zero, Fp2.zero]

def fp12Mul (a b : Fp12) : Fp12 :=
  let prod : Array Fp2 := (Array.range 11).map fun k =>
    (List.range 6).foldl (init := Fp2.zero) fun acc i =>
      if i ≤ k && k - i < 6 then acc.add (a[i]!.mul b[k - i]!) else acc
  (Array.range 6).map fun k => if k < 5 then prod[k]!.add (prod[k + 6]!.mul xi) else prod[k]!

/-- Conjugation over `Fp6`: `w ↦ -w`. -/
def fp12Conj (a : Fp12) : Fp12 := a.mapIdx fun k c => if k % 2 = 1 then c.neg else c

def fp12Pow (a : Fp12) (e : Nat) (bits : Nat) : Fp12 := go bits e a fp12One
where
  go : Nat → Nat → Fp12 → Fp12 → Fp12
    | 0, _, _, acc => acc
    | n + 1, e, b, acc => go n (e / 2) (fp12Mul b b) (if e % 2 = 1 then fp12Mul acc b else acc)

/-- The line through the twist point `T` with slope `l` (on the twist),
evaluated at `P ∈ G1` after mapping `T` to `E(Fp12)` by
`(x, y) ↦ (x/w², y/w³)`, and scaled by `w³`, which the final
exponentiation removes. -/
def line (l xT yT : Fp2) (pt : Nat × Nat) : Fp12 :=
  #[(l.mul xT).sub yT, Fp2.zero, (l.scale pt.1).neg, ⟨pt.2, 0⟩, Fp2.zero, Fp2.zero]

/-- Miller's algorithm for `f_{|x|,Q}(P)`. -/
def miller (pt : Nat × Nat) (q : Fp2 × Fp2) : Fp12 :=
  let step (st : Fp12 × G2) (bit : Bool) : Fp12 × G2 :=
    let (f, t) := st
    let (f, t) := match t with
      | some (x, y) =>
        let l := ((x.mul x).scale 3).mul (y.scale 2).inv
        (fp12Mul (fp12Mul f f) (line l x y pt), g2Add t t)
      | none => (fp12Mul f f, none)
    if !bit then (f, t)
    else match t with
      | some (x, y) =>
        if x == q.1 then (f, g2Add t (some q))
        else
          let l := (q.2.sub y).mul (q.1.sub x).inv
          (fp12Mul f (line l x y pt), g2Add t (some q))
      | none => (f, some q)
  let bits : List Bool := (List.range 63).map fun i => decide (xAbs / 2 ^ (62 - i) % 2 = 1)
  (bits.foldl step (fp12One, some q)).1

/-- The exponent of the final exponentiation.  It is three times
`(p¹² - 1) / r`: `blst` (and so every Solana client) uses an addition chain
for the hard part that computes the cube of the usual reduced pairing,
which is as good a pairing since 3 does not divide `r`. -/
def finalExponent : Nat := 3 * ((p ^ 12 - 1) / r)

/-- The product of the pairings `e(P, Q)` of the given pairs, whose points
must be in the order-`r` subgroups and not at infinity. -/
def pairingProduct (pairs : List ((Nat × Nat) × (Fp2 × Fp2))) : Fp12 :=
  let f := pairs.foldl (init := fp12One) fun acc (a, b) => fp12Mul acc (miller a b)
  fp12Pow (fp12Conj f) finalExponent 4320

end Svm.Crypto.Bls12381
