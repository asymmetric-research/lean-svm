import Svm.Spec.Crypto.Bn254
import Svm.Spec.Crypto.Bls12381Sig

namespace Svm.Test.PairingTower
open Crypto

example (x y : Fp p) : (x == y) = true ↔ x = y := by simp
example (x y : Crypto.PairingTower.Fp2 p) : (x == y) = true ↔ x = y := by simp

def run : IO Unit := do
  unless Fp.ofCanonical? 7 6 == some 6 && (Fp.ofCanonical? 7 7).isNone &&
      Fp.reduce 7 20 == 6 do
    throw (IO.userError "canonical and reducing field constructors")

  let u : Crypto.PairingTower.Fp2 7 := ⟨1, 2⟩
  let v : Crypto.PairingTower.Fp2 7 := ⟨4, 6⟩
  unless u - v == ⟨4, 3⟩ && u * u⁻¹ == 1 && u ^ 2 == u * u && u ^ 0 == 1 do
    throw (IO.userError "quadratic field arithmetic")

  -- Reducing a flagged x = p to zero would decode the G1 point (0, ±2).
  let wide := Bls12381.be48 Bls12381.p
  let compressed := wide.set! 0 (wide.get! 0 ||| 0x80)
  unless (Bls12381.g1Uncompress compressed).isNone &&
      (Bls12381.fp2Parse (compressed ++ Bytes.zeros 48) true).isNone &&
      (Bls12381.fp2Parse (Bytes.zeros 48 ++ wide) false).isNone do
    throw (IO.userError "accepted an out-of-range BLS coordinate")

  -- (0,2) on BLS G1 has order three: its tangent is horizontal. The
  -- scalar 2^256 is 1 mod 3, but would be zero in a 256-step ladder.
  let pt : Bls12381.G1 := some (0, 2)
  unless Bls12381.g1Mul (2^256) pt == pt && (Bls12381.g1Mul 0 pt).isNone do
    throw (IO.userError "wide G1 scalar or identity")

  -- w^6 reduces to a different non-residue in each tower.
  let w (p : Nat) [NeZero p] : Crypto.PairingTower.Fp12 p := #v[0, 1, 0, 0, 0, 0]
  unless Bn254.fp12Pow (w Bn254.p) 6 == #v[⟨9, 1⟩, 0, 0, 0, 0, 0] &&
      Bls12381.fp12Pow (w Bls12381.p) 6 == #v[⟨1, 1⟩, 0, 0, 0, 0, 0] do
    throw (IO.userError "wrong Fp12 reduction")

  -- 2 has order three mod 7. The top bit above both former final-power
  -- bounds contributes even when the low bits alone would give one.
  let base : Crypto.PairingTower.Fp12 7 := #v[⟨2, 0⟩, 0, 0, 0, 0, 0]
  unless Crypto.PairingTower.fp12Pow ⟨1, 1⟩ base (2^4320) == base do
    throw (IO.userError "wide Fp12 exponent truncated")

  -- blst_hash_to_g2("abc", popDst), in (real, imaginary) coefficient order.
  -- This exercises the full cofactor, which is wider than a G2 syscall scalar.
  let expected : Bls12381.G2 := some
    (⟨0x068d94d16ded046cd523445e9985ff26337cfd47e406568043e879328ec5d51175a66eab9abe35fc1b3f086a0675477e,
      0x09be090e9a27aeb3f213a3d545ee6aab3395ffd61fdcdf4c7c7ffdec8a23c6d66a86289bc523ac26f843aa14adecd21c⟩,
     ⟨0x0c024773094c6fc8f62b8464ba51bb2757866b28ded1279b8c7a50354623aab3ffddc279e4f3dd74b6364ff43b45e120,
      0x03b17ef082a0cc14fd488cb9a7912b87de61ebe262f4292777c880407840360bc77608c3ead99ba6356d82b4bca57c4d⟩)
  unless Bls12381.hashToG2 "abc".toUTF8 Bls12381.popDst == expected do
    throw (IO.userError "BLS12-381 hash-to-G2 disagrees with blst")

end Svm.Test.PairingTower
