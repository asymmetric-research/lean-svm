import Svm.Spec.Crypto.PairingTower

/-!
# BN254 (alt_bn128)

The pairing-friendly curve of EIP-196/197: `G1` is `y² = x³ + 3` over the
prime field `Fp`, `G2` the order-`r` subgroup of the twist
`y² = x³ + 3/(9+i)` over `Fp2 = Fp[i]/(i² + 1)`.
Firedancer: `src/ballet/bn254`.  Agave: `solana-bn254` (arkworks).

Points use affine coordinates. Elements of `Fp12` are polynomials of
degree below 6 in `w` over `Fp2` with `w⁶ = 9 + i`.

The pairing check uses the reduced Tate pairing.  Whether a product of
pairings is one does not depend on which non-degenerate pairing is used,
since any two differ by a power coprime to `r`.
-/

namespace Svm.Crypto.Bn254

/-- The base field prime. -/
def p : Nat := 21888242871839275222246405745257275088696311157297823662689037894645226208583
/-- The group order. -/
def r : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

instance : NeZero p := ⟨by decide⟩
instance : NeZero r := ⟨by decide⟩

abbrev Fp2 := PairingTower.Fp2 p
abbrev G1 := PairingTower.G1 p
abbrev G2 := PairingTower.G2 p
abbrev Fp12 := PairingTower.Fp12 p

/-- The divisive twist `y² = x³ + 3/ξ`, with `ξ = 9+i`. -/
def xi : Fp2 := ⟨9, 1⟩
def g1Curve : Weierstrass (Fp p) := ⟨0, 3⟩
def g2Curve : Weierstrass Fp2 := ⟨0, (xi⁻¹).scale g1Curve.b⟩

abbrev g1Add := PairingTower.add g1Curve
abbrev g2Add := PairingTower.add g2Curve
abbrev g1Mul := PairingTower.mul g1Curve
abbrev g2Mul := PairingTower.mul g2Curve
def g2InSubgroup (pt : G2) : Bool := (g2Mul r pt).isNone

abbrev fp12One : Fp12 := PairingTower.fp12One
abbrev fp12Mul := PairingTower.fp12Mul xi
abbrev fp12Pow := PairingTower.fp12Pow xi
def fp12IsOne (a : Fp12) : Bool := a == fp12One

/-- The line through `T` with slope `l`, evaluated at the image
`(x·w², y·w³)` of a twist point in `E(Fp12)`. -/
def line (l xT yT : Fp p) (q : Fp2 × Fp2) : Fp12 :=
  #[⟨l * xT - yT, 0⟩, 0, q.1.scale (-l), q.2, 0, 0]

/-- Miller's algorithm for `f_{r,P}` evaluated at `Q`, most significant bit
of `r` first.  Vertical lines are left out: their values lie in a proper
subfield and are killed by the final exponentiation. -/
def miller (pt : Fp p × Fp p) (q : Fp2 × Fp2) : Fp12 :=
  PairingTower.miller g1Curve xi r pt (fun l x y => line l x y q)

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
