import Svm.Spec.Crypto.PairingTower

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

abbrev Fp2 := PairingTower.Fp2 p
abbrev G1 := PairingTower.G1
abbrev G2 := PairingTower.G2 p
abbrev Fp12 := PairingTower.Fp12 p

abbrev fadd := PairingTower.fadd p
abbrev fsub := PairingTower.fsub p
abbrev fmul := PairingTower.fmul p
abbrev fneg := PairingTower.fneg p
abbrev finv := PairingTower.finv p
abbrev fsqrt := PairingTower.fsqrt p
abbrev fIsLargest := PairingTower.fIsLargest p
abbrev Fp2.mk := @PairingTower.Fp2.mk p
abbrev Fp2.zero : Fp2 := PairingTower.Fp2.zero
abbrev Fp2.one : Fp2 := PairingTower.Fp2.one

/-- The multiplicative twist `y² = x³ + 4ξ`, with `ξ = 1+i`. -/
def xi : Fp2 := ⟨1, 1⟩
def g1B : Nat := 4
def g2B : Fp2 := xi.scale g1B

abbrev g1OnCurve := PairingTower.g1OnCurve p g1B
abbrev g2OnCurve := PairingTower.g2OnCurve g2B
abbrev g1Add := PairingTower.g1Add p
abbrev g2Add := @PairingTower.g2Add p
abbrev g1Mul := PairingTower.g1Mul p
abbrev g2Mul := @PairingTower.g2Mul p
def g1Neg (a : G1) : G1 := a.map fun (x, y) => (x, fneg y)
def g2Neg (a : G2) : G2 := a.map fun (x, y) => (x, y.neg)
def g1InSubgroup (pt : G1) : Bool := (g1Mul r pt).isNone
def g2InSubgroup (pt : G2) : Bool := (g2Mul r pt).isNone

abbrev fp12One : Fp12 := PairingTower.fp12One
abbrev fp12Mul := PairingTower.fp12Mul xi
abbrev fp12Pow := PairingTower.fp12Pow xi
/-- Conjugation over `Fp6`: `w ↦ -w`. -/
def fp12Conj (a : Fp12) : Fp12 := a.mapIdx fun k c => if k % 2 = 1 then c.neg else c

/-- The line through the twist point `T` with slope `l` (on the twist),
evaluated at `P ∈ G1` after mapping `T` to `E(Fp12)` by
`(x, y) ↦ (x/w², y/w³)`, and scaled by `w³`, which the final
exponentiation removes. -/
def line (l xT yT : Fp2) (pt : Nat × Nat) : Fp12 :=
  #[(l.mul xT).sub yT, Fp2.zero, (l.scale pt.1).neg, ⟨pt.2, 0⟩, Fp2.zero, Fp2.zero]

/-- Miller's algorithm for `f_{|x|,Q}(P)`. -/
def miller (pt : Nat × Nat) (q : Fp2 × Fp2) : Fp12 :=
  (PairingTower.twistField p).miller xi xAbs q (fun l x y => line l x y pt)

/-- The exponent of the final exponentiation.  It is three times
`(p¹² - 1) / r`: `blst` (and so every Solana client) uses an addition chain
for the hard part that computes the cube of the usual reduced pairing,
which is as good a pairing since 3 does not divide `r`. -/
def finalExponent : Nat := 3 * ((p ^ 12 - 1) / r)

/-- The product of the pairings `e(P, Q)` of the given pairs, whose points
must be in the order-`r` subgroups and not at infinity. -/
def pairingProduct (pairs : List ((Nat × Nat) × (Fp2 × Fp2))) : Fp12 :=
  let f := pairs.foldl (init := fp12One) fun acc (a, b) => fp12Mul acc (miller a b)
  fp12Pow (fp12Conj f) finalExponent

end Svm.Crypto.Bls12381
