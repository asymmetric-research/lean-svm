import Svm.Spec.Crypto.Ed25519

/-!
# BN254 (alt_bn128)

The pairing-friendly curve of EIP-196/197: `G1` is `y² = x³ + 3` over the
prime field `Fp`, `G2` the order-`r` subgroup of the twist
`y² = x³ + 3/(9+i)` over `Fp2 = Fp[i]/(i² + 1)`.
Firedancer: `src/ballet/bn254`.  Agave: `solana-bn254` (arkworks).

Everything is written for clarity, not speed: affine coordinates, field
elements as natural numbers, and `Fp12` as polynomials of degree below 6
in `w` over `Fp2` with `w⁶ = 9 + i`.

The pairing check uses the reduced Tate pairing.  Whether a product of
pairings is one does not depend on which non-degenerate pairing is used,
since any two differ by a power coprime to `r`.
-/

namespace Svm.Crypto.Bn254


/-- The base field prime. -/
def p : Nat := 21888242871839275222246405745257275088696311157297823662689037894645226208583
/-- The group order. -/
def r : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

def fadd (a b : Nat) : Nat := (a + b) % p
def fsub (a b : Nat) : Nat := (a + p - b % p) % p
def fmul (a b : Nat) : Nat := a * b % p
def fneg (a : Nat) : Nat := (p - a % p) % p
def finv (a : Nat) : Nat := powMod a (p - 2) p

/-- A square root in `Fp` (`p ≡ 3 mod 4`), if one exists. -/
def fsqrt (a : Nat) : Option Nat :=
  let x := powMod a ((p + 1) / 4) p
  if x * x % p = a % p then some x else none

/-- "Negative": above `(p - 1) / 2`. -/
def fIsNeg (a : Nat) : Bool := a > (p - 1) / 2

/-! ## Fp2 -/

/-- `c0 + c1·i`. -/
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

/-- Firedancer `fd_bn254_fp2_is_neg_nm`. -/
def isNeg (a : Fp2) : Bool := if a.c1 = 0 then fIsNeg a.c0 else fIsNeg a.c1

/-- Firedancer `fd_bn254_fp2_sqrt`: a square root, if one exists. -/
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

/-- `ξ = 9 + i`, the non-residue that defines the twist and `Fp12`. -/
def xi : Fp2 := ⟨9, 1⟩

/-! ## Curves -/

/-- An affine point; `none` is the point at infinity. -/
abbrev G1 := Option (Nat × Nat)
abbrev G2 := Option (Fp2 × Fp2)

def g1B : Nat := 3
/-- The twist's constant `3 / ξ`. -/
def g2B : Fp2 := (Fp2.mk 3 0).mul xi.inv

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

/-- `[k]P` by double-and-add over `bits` bits. -/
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

/-- Membership in the order-`r` subgroup of the twist. -/
def g2InSubgroup (pt : G2) : Bool := (g2Mul r pt).isNone

/-! ## Fp12 and the pairing check -/

/-- Six coefficients over `Fp2`, in powers of `w`, with `w⁶ = ξ`. -/
abbrev Fp12 := Array Fp2

def fp12One : Fp12 := #[Fp2.one, Fp2.zero, Fp2.zero, Fp2.zero, Fp2.zero, Fp2.zero]

def fp12Mul (a b : Fp12) : Fp12 :=
  -- Schoolbook product of degree up to 10, then `w^(6+k) = ξ·w^k`.
  let prod : Array Fp2 := (Array.range 11).map fun k =>
    (List.range 6).foldl (init := Fp2.zero) fun acc i =>
      if i ≤ k && k - i < 6 then acc.add (a[i]!.mul b[k - i]!) else acc
  (Array.range 6).map fun k => if k < 5 then prod[k]!.add (prod[k + 6]!.mul xi) else prod[k]!

def fp12IsOne (a : Fp12) : Bool := a == fp12One

/-- `a ^ e` by square-and-multiply over `bits` bits, least significant
first. -/
def fp12Pow (a : Fp12) (e : Nat) (bits : Nat) : Fp12 := go bits e a fp12One
where
  go : Nat → Nat → Fp12 → Fp12 → Fp12
    | 0, _, _, acc => acc
    | n + 1, e, b, acc => go n (e / 2) (fp12Mul b b) (if e % 2 = 1 then fp12Mul acc b else acc)

/-- The line through `T` with slope `l`, evaluated at the image
`(x·w², y·w³)` of a twist point in `E(Fp12)`. -/
def line (l xT yT : Nat) (q : Fp2 × Fp2) : Fp12 :=
  #[⟨fsub (fmul l xT) yT, 0⟩, Fp2.zero, (q.1.scale (fneg l)), q.2, Fp2.zero, Fp2.zero]

/-- Miller's algorithm for `f_{r,P}` evaluated at `Q`, most significant bit
of `r` first.  Vertical lines are left out: their values lie in a proper
subfield and are killed by the final exponentiation. -/
def miller (pt : Nat × Nat) (q : Fp2 × Fp2) : Fp12 :=
  let step (st : Fp12 × G1) (bit : Bool) : Fp12 × G1 :=
    let (f, t) := st
    -- Doubling.
    let (f, t) := match t with
      | some (x, y) =>
        let l := fmul (fmul 3 (fmul x x)) (finv (fmul 2 y))
        (fp12Mul (fp12Mul f f) (line l x y q), g1Add t t)
      | none => (fp12Mul f f, none)
    if !bit then (f, t)
    else match t with
      | some (x, y) =>
        if x = pt.1 then (f, g1Add t (some pt))
        else
          let l := fmul (fsub pt.2 y) (finv (fsub pt.1 x))
          (fp12Mul f (line l x y q), g1Add t (some pt))
      | none => (f, some pt)
  let bits : List Bool := (List.range 253).map fun i => decide (r / 2 ^ (252 - i) % 2 = 1)
  (bits.foldl step (fp12One, some pt)).1

/-- The exponent `(p¹² - 1) / r` of the final exponentiation. -/
def finalExponent : Nat := (p ^ 12 - 1) / r

/-- Whether the product of the pairings of the given pairs is one.  Pairs
with a point at infinity contribute one.  The `G2` points must lie in the
order-`r` subgroup. -/
def pairingProductIsOne (pairs : List (G1 × G2)) : Bool :=
  let f := pairs.foldl (init := fp12One) fun acc (a, b) =>
    match a, b with
    | some pt, some q => fp12Mul acc (miller pt q)
    | _, _ => acc
  fp12IsOne (fp12Pow f finalExponent 2800)

end Svm.Crypto.Bn254
