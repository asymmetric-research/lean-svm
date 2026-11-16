import Svm.Spec.Crypto.Bls12381Iso
import Svm.Spec.Crypto.Bls12381Enc
import Svm.Spec.Crypto.Sha256

/-!
# BLS signatures on BLS12-381

Hashing to `G2` (RFC 9380, suite `BLS12381G2_XMD:SHA-256_SSWU_RO_`) and
signature verification with public keys in `G1` (the IETF BLS signature
draft, `CoreVerify`).  Firedancer: `fd_bls12_381_core_verify`,
`fd_bls12_381_proof_of_possession_verify` (`src/ballet/bls/fd_bls12_381.c`),
which call `blst_hash_to_g2`.  Agave: `solana-bls-signatures`.
-/

namespace Svm.Crypto.Bls12381

/-- RFC 9380 `expand_message_xmd` with SHA-256. -/
def expandMessageXmd (msg dst : ByteArray) (len : Nat) : ByteArray :=
  let dstPrime := dst ++ ByteArray.mk #[UInt8.ofNat dst.size]
  let ell := (len + 31) / 32
  let b0 := Sha256.hash (zeroBytes 64 ++ msg
    ++ ByteArray.mk #[UInt8.ofNat (len / 256), UInt8.ofNat (len % 256), 0] ++ dstPrime)
  let b1 := Sha256.hash (b0 ++ ByteArray.mk #[1] ++ dstPrime)
  let (out, _) := (List.range (ell - 1)).foldl (init := (b1, b1)) fun (out, prev) i =>
    let x := ByteArray.mk ((Array.range 32).map fun k => b0.get! k ^^^ prev.get! k)
    let b := Sha256.hash (x ++ ByteArray.mk #[UInt8.ofNat (i + 2)] ++ dstPrime)
    (out ++ b, b)
  out.extract 0 len

/-- RFC 9380 `hash_to_field` for two elements of `Fp2`. -/
def hashToField (msg dst : ByteArray) : Fp2 × Fp2 :=
  let u := expandMessageXmd msg dst 256
  let e (i : Nat) : Nat := beNat (u.extract (64 * i) (64 * i + 64)) % p
  (⟨e 0, e 1⟩, ⟨e 2, e 3⟩)

/-- The curve `E2'`, isogenous to the twist: `y² = x³ + 240i·x + 1012(1+i)`. -/
def isoA : Fp2 := ⟨0, 240⟩
def isoB : Fp2 := ⟨1012, 1012⟩
/-- The constant `Z = -(2 + i)` of the simplified SWU map. -/
def sswuZ : Fp2 := (Fp2.mk 2 1).neg

/-- RFC 9380 `sgn0` for `Fp2`. -/
def sgn0 (a : Fp2) : Bool := a.c0 % 2 = 1 || (a.c0 = 0 && a.c1 % 2 = 1)

/-- The simplified SWU map to `E2'`. -/
def sswu (u : Fp2) : Fp2 × Fp2 :=
  let g (x : Fp2) : Fp2 := (((x.mul x).mul x).add (isoA.mul x)).add isoB
  let zu2 := sswuZ.mul (u.mul u)
  let tv1 := (zu2.mul zu2).add zu2
  let x1 := if tv1.isZero then isoB.mul (sswuZ.mul isoA).inv
    else (isoB.neg.mul isoA.inv).mul (Fp2.one.add tv1.inv)
  let x2 := zu2.mul x1
  let (x, y) := match (g x1).sqrt with
    | some y => (x1, y)
    | none => (x2, ((g x2).sqrt).getD Fp2.zero)
  (x, if sgn0 u != sgn0 y then y.neg else y)

/-- Value at `x` of the polynomial with the given coefficients, lowest
degree first, and an optional leading 1. -/
def polyEval (coeffs : List Fp2) (monic : Bool) (x : Fp2) : Fp2 :=
  coeffs.foldr (fun c acc => (acc.mul x).add c) (if monic then Fp2.one else Fp2.zero)

/-- The 3-isogeny from `E2'` to the twist. -/
def isoMap (pt : Fp2 × Fp2) : G2 :=
  let (x, y) := pt
  let xDen := polyEval Iso.xDen true x
  let yDen := polyEval Iso.yDen true x
  if xDen.isZero || yDen.isZero then none
  else some ((polyEval Iso.xNum false x).mul xDen.inv,
             (y.mul (polyEval Iso.yNum false x)).mul yDen.inv)

/-- The effective cofactor of `G2`: `h₂ · (3z² - 3)` for the curve
parameter `z = -|x|`. -/
def hEff : Nat :=
  let z : Int := -(xAbs : Int)
  let h2 := (z ^ 8 - 4 * z ^ 7 + 5 * z ^ 6 - 4 * z ^ 4 + 6 * z ^ 3 - 4 * z ^ 2 - 4 * z + 13) / 9
  (h2 * (3 * z ^ 2 - 3)).toNat

/-- RFC 9380 `hash_to_curve` to `G2`. -/
def hashToG2 (msg dst : ByteArray) : G2 :=
  let (u0, u1) := hashToField msg dst
  g2Mul hEff (g2Add (isoMap (sswu u0)) (isoMap (sswu u1))) 640

/-- The generator of `G1`. -/
def g1Generator : Nat × Nat :=
  (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
   0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)

def fp12IsOne (a : Fp12) : Bool := a == fp12One

/-- Firedancer `fd_bls12_381_core_verify`: `e(pk, H(msg)) = e(g1, sig)` for
a compressed public key in `G1` (not the point at infinity) and a
compressed signature in `G2`. -/
def coreVerify (msg signature publicKey dst : ByteArray) : Bool :=
  match g1Uncompress publicKey, g2Uncompress signature with
  | some (some pk), some sig =>
    g1InSubgroup (some pk) && g2InSubgroup sig &&
      (match hashToG2 msg dst, sig with
       | some h, some s =>
         fp12IsOne (pairingProduct [(pk, h), ((g1Generator.1, fneg g1Generator.2), s)])
       | _, _ => false)
  | _, _ => false

/-- Domain separation tag of a proof of possession. -/
def popDst : ByteArray := "BLS_POP_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_".toUTF8

/-- Firedancer `fd_bls12_381_proof_of_possession_verify`: the proof is a
signature, under the key, of a message that must contain the key. -/
def proofOfPossessionVerify (msg proof publicKey : ByteArray) : Bool :=
  msg.size ≥ 48 && coreVerify msg proof publicKey popDst

end Svm.Crypto.Bls12381
