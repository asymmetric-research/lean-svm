import Svm.Spec.Crypto.PairingTower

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

/-- The divisive twist `y² = x³ + 3/ξ`, with `ξ = 9+i`. -/
def xi : Fp2 := ⟨9, 1⟩
def g1B : Nat := 3
def g2B : Fp2 := xi.inv.scale g1B

abbrev g1OnCurve := PairingTower.g1OnCurve p g1B
abbrev g2OnCurve := PairingTower.g2OnCurve g2B
abbrev g1Add := PairingTower.g1Add p
abbrev g2Add := @PairingTower.g2Add p
abbrev g1Mul := PairingTower.g1Mul p
abbrev g2Mul := @PairingTower.g2Mul p
def g2InSubgroup (pt : G2) : Bool := (g2Mul r pt).isNone

abbrev fp12One : Fp12 := PairingTower.fp12One
abbrev fp12Mul := PairingTower.fp12Mul xi
abbrev fp12Pow := PairingTower.fp12Pow xi
def fp12IsOne (a : Fp12) : Bool := a == fp12One

/-- The line through `T` with slope `l`, evaluated at the image
`(x·w², y·w³)` of a twist point in `E(Fp12)`. -/
def line (l xT yT : Nat) (q : Fp2 × Fp2) : Fp12 :=
  #[⟨fsub (fmul l xT) yT, 0⟩, Fp2.zero, (q.1.scale (fneg l)), q.2, Fp2.zero, Fp2.zero]

/-- Miller's algorithm for `f_{r,P}` evaluated at `Q`, most significant bit
of `r` first.  Vertical lines are left out: their values lie in a proper
subfield and are killed by the final exponentiation. -/
def miller (pt : Nat × Nat) (q : Fp2 × Fp2) : Fp12 :=
  (PairingTower.baseField p).miller xi r pt (fun l x y => line l x y q)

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
  fp12IsOne (fp12Pow f finalExponent)

end Svm.Crypto.Bn254
