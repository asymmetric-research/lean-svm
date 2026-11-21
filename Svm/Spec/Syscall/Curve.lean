import Svm.Spec.Syscall.Ctx
import Svm.Spec.Crypto.Ristretto
import Svm.Spec.Crypto.Bls12381Enc
import Svm.Spec.Crypto.Secp256r1

/-!
# Curve syscalls

Models: Firedancer `src/flamenco/vm/syscall/fd_vm_syscall_curve.c`
(`sol_curve_validate_point`, `sol_curve_group_op`,
`sol_curve_multiscalar_mul`).
Agave: `syscalls/src/lib.rs` (`SyscallCurvePointValidation`,
`SyscallCurveGroupOps`, `SyscallCurveMultiscalarMultiplication`).

Group arithmetic on Curve25519, in its Edwards form and as the Ristretto
group. Invalid points or scalars are reported in `r0` (1); SIMD-0137
requires unsupported curve or operation selectors to abort instead.

SIMD-0388 adds operations on the BLS12-381 groups `G1` and `G2`, with point
decompression and the pairing (`sol_curve_decompress`,
`sol_curve_pairing_map`).

SIMD-0565 adds operations on secp256r1, with point decompression, once
`secp256r1_syscall_enabled` is active (curve id 7; bit 7 selects big
endian).  Points are 64 bytes, x ‖ y, and 64 zero bytes are the point at
infinity (`Svm/Spec/Crypto/Secp256r1.lean`).
-/

namespace Svm.Sys

open Crypto.Ed25519

def curveEdwards : Nat := 0
def curveRistretto : Nat := 1
/-- BLS12-381 G1 and G2, little endian; bit 7 selects big endian. -/
def curveBlsG1 : Nat := 5
def curveBlsG2 : Nat := 6
def curveSecp256r1 : Nat := 7

/-- Compute unit costs: validate, add, subtract, multiply, and the base and
per-point cost of a multiscalar multiplication. -/
structure CurveCosts where
  validate : Nat
  add : Nat
  sub : Nat
  mul : Nat
  msmBase : Nat
  msmIncr : Nat

def edwardsCosts : CurveCosts :=
  { validate := 159, add := 473, sub := 475, mul := 2177, msmBase := 2273, msmIncr := 758 }
def ristrettoCosts : CurveCosts :=
  { validate := 169, add := 521, sub := 519, mul := 2208, msmBase := 2303, msmIncr := 788 }

/-- Decoding and encoding of the points of a Curve25519 group. -/
structure Group where
  decode : ByteArray → Option Point
  encode : Point → ByteArray
  costs : CurveCosts
  /-- Encoding of the neutral element. -/
  identity : ByteArray

def edwards : Group :=
  { decode := decompress, encode := compress, costs := edwardsCosts
    identity := ByteArray.mk ((Array.range 32).map fun i => if i = 0 then 1 else 0) }
def ristretto : Group :=
  { decode := Ristretto.decode, encode := Ristretto.encode, costs := ristrettoCosts
    identity := zeros 32 }

/-- The Curve25519 group a curve id names; any other id is invalid here. -/
def curveGroup (curveId : Nat) : SysM Group := do
  if curveId = curveEdwards then return edwards
  if curveId = curveRistretto then return ristretto
  fail .syscall

/-! ## secp256r1

Firedancer checks the feature gate before anything else; without it the
secp256r1 ids are invalid like unknown ones. -/

def isP256 (curveId : Nat) : Bool := curveId < 256 && curveId % 128 = curveSecp256r1

def p256Enabled : SysM Unit := do
  if !(← getCtx).features.active .secp256r1_syscall_enabled then fail .syscall

/-- Store a 64-byte secp256r1 result and set r0 = 0, or set r0 = 1 if the
inputs were invalid. -/
def p256Result (resultAddr : Nat) : Option ByteArray → SysM Unit
  | none => setR0 1
  | some bytes => do
    let [out] ← translateMut [{ vaddr := resultAddr, align := 1, sz := 64, isSlice := false }]
      | fail .syscall
    writeSlice out bytes
    setR0 0

/-- `sol_curve_group_op` on secp256r1: add or subtract two points, or
multiply a point (right) by a scalar (left). -/
def p256GroupOp (curveId op leftAddr rightAddr resultAddr : Nat) : SysM Unit := do
  p256Enabled
  if op > 2 then fail .syscall
  charge (if op = 2 then 9000 else 520)
  let leftSz := if op = 2 then 32 else 64
  let left ← readBytes (← ld leftAddr 1 leftSz) leftSz
  let right ← readBytes (← ld rightAddr 1 64) 64
  let be := curveId ≥ 128
  p256Result resultAddr <|
    if op = 0 then Crypto.Secp256r1.add left right be
    else if op = 1 then Crypto.Secp256r1.sub left right be
    else Crypto.Secp256r1.mul left right be


def isBlsGroup (curveId : Nat) : Bool :=
  curveId < 256 && (curveId % 128 = curveBlsG1 || curveId % 128 = curveBlsG2)

/-- `sol_curve_validate_point`: r0 = 0 if the bytes encode a point. -/
def curveValidatePoint : Syscall := fun curveId pointAddr _ _ _ => do
  if isP256 curveId then
    p256Enabled
    charge 20
    let bytes ← readBytes (← ld pointAddr 1 64) 64
    setR0 (if Crypto.Secp256r1.validate bytes (curveId ≥ 128) then 0 else 1)
    return
  if isBlsGroup curveId then
    let be := curveId ≥ 128
    if curveId % 128 = curveBlsG1 then
      charge 1565
      let bytes ← readBytes (← ld pointAddr 1 96) 96
      setR0 (if (Crypto.Bls12381.g1InChecked bytes be).isSome then 0 else 1)
    else
      charge 1968
      let bytes ← readBytes (← ld pointAddr 1 192) 192
      setR0 (if (Crypto.Bls12381.g2InChecked bytes be).isSome then 0 else 1)
    return
  let g ← curveGroup curveId
  charge g.costs.validate
  let bytes ← readBytes (← ld pointAddr 1 32) 32
  setR0 (if (g.decode bytes).isSome then 0 else 1)

open Crypto.Bls12381 in
/-- `sol_curve_group_op` on a BLS12-381 group.  Addition and subtraction
take any points of the curve; multiplication takes a point of the subgroup
and a scalar below the group order. -/
def blsGroupOp (curveId op leftAddr rightAddr resultAddr : Nat) : SysM Unit := do
  let be := curveId ≥ 128
  let isG1 := curveId % 128 = curveBlsG1
  let ptSz := if isG1 then 96 else 192
  if op > 2 then fail .syscall
  let cost := if isG1 then (if op = 0 then 128 else if op = 1 then 129 else 4627)
    else (if op = 0 then 203 else if op = 1 then 204 else 8255)
  charge cost
  let leftSz := if op = 2 then 32 else ptSz
  let left ← readBytes (← ld leftAddr 1 leftSz) leftSz
  let right ← readBytes (← ld rightAddr 1 ptSz) ptSz
  let result : Option ByteArray :=
    if isG1 then
      if op = 2 then do
        let pt ← g1InChecked right be
        let k ← scalarIn left be
        pure (g1Out (g1Mul k pt) be)
      else do
        let a ← g1In left be
        let b ← g1In right be
        pure (g1Out (g1Add a (if op = 0 then b else g1Neg b)) be)
    else
      if op = 2 then do
        let pt ← g2InChecked right be
        let k ← scalarIn left be
        pure (g2Out (g2Mul k pt) be)
      else do
        let a ← g2In left be
        let b ← g2In right be
        pure (g2Out (g2Add a (if op = 0 then b else g2Neg b)) be)
  match result with
  | none => setR0 1
  | some bytes =>
    let [out] ← translateMut [{ vaddr := resultAddr, align := 1, sz := ptSz, isSlice := false }]
      | fail .syscall
    writeSlice out bytes
    setR0 0

/-- `sol_curve_group_op`: add or subtract two points, or multiply a point
(right) by a scalar (left). -/
def curveGroupOp : Syscall := fun curveId op leftAddr rightAddr resultAddr => do
  if isP256 curveId then
    p256GroupOp curveId op leftAddr rightAddr resultAddr
    return
  if isBlsGroup curveId then
    blsGroupOp curveId op leftAddr rightAddr resultAddr
    return
  let g ← curveGroup curveId
  let cost ← match op with
    | 0 => pure g.costs.add
    | 1 => pure g.costs.sub
    | 2 => pure g.costs.mul
    | _ => fail .syscall
  charge cost
  let left ← readBytes (← ld leftAddr 1 32) 32
  let right ← readBytes (← ld rightAddr 1 32) 32
  let result : Option Point :=
    if op = 2 then
      if !scalarCanonical left then none
      else (g.decode right).map fun pt => Point.mul (loadLE left 0 32) pt
    else do
      let a ← g.decode left
      let b ← g.decode right
      pure (if op = 0 then a.add b else a.add b.neg)
  match result with
  | none => setR0 1
  | some r =>
    let [out] ← translateMut [{ vaddr := resultAddr, align := 1, sz := 32, isSlice := false }]
      | fail .syscall
    writeSlice out (g.encode r)
    setR0 0

/-- Most points a multiscalar multiplication takes. -/
def msmMaxPoints : Nat := 512

/-- `sol_curve_multiscalar_mul`: the sum of the points multiplied by their
scalars. -/
def curveMultiscalarMul : Syscall := fun curveId scalarsAddr pointsAddr len resultAddr => do
  if len > msmMaxPoints then fail .syscall
  if isP256 curveId then
    p256Enabled
    charge (satAdd 9000 (satMul 3800 (len - 1)))
    if len = 0 then
      let out ← st resultAddr 1 64
      writeBytes out (zeros 64)
      setR0 0
    else
      let scalars ← readBytes (← ld scalarsAddr 1 (len * 32)) (len * 32)
      let points ← readBytes (← ld pointsAddr 1 (len * 64)) (len * 64)
      p256Result resultAddr (Crypto.Secp256r1.msm scalars points len (curveId ≥ 128))
    return
  let g ← curveGroup curveId
  charge (satAdd g.costs.msmBase (satMul g.costs.msmIncr (len - 1)))
  if len = 0 then
    let out ← st resultAddr 1 32
    writeBytes out g.identity
    setR0 0
  else
    let scalars ← readBytes (← ld scalarsAddr 1 (len * 32)) (len * 32)
    let points ← readBytes (← ld pointsAddr 1 (len * 32)) (len * 32)
    let item (i : Nat) : ByteArray × ByteArray := (scalars.extract (32 * i) (32 * i + 32), points.extract (32 * i) (32 * i + 32))
    let result : Option Point :=
      if (List.range len).any fun i => !scalarCanonical (item i).1 then none
      else (List.range len).foldlM (init := Point.identity) fun acc i => do
        let pt ← g.decode (item i).2
        pure (acc.add (Point.mul (loadLE (item i).1 0 32) pt))
    match result with
    | none => setR0 1
    | some r =>
      let [out] ← translateMut [{ vaddr := resultAddr, align := 1, sz := 32, isSlice := false }]
        | fail .syscall
      writeSlice out (g.encode r)
      setR0 0

/-- `sol_curve_decompress`: a compressed BLS12-381 point of the subgroup,
or a compressed secp256r1 point, uncompressed. -/
def curveDecompress : Syscall := fun curveId pointAddr resultAddr _ _ => do
  if isP256 curveId then
    p256Enabled
    charge 610
    let bytes ← readBytes (← ld pointAddr 1 33) 33
    p256Result resultAddr (Crypto.Secp256r1.decompress bytes (curveId ≥ 128))
    return
  if !isBlsGroup curveId then
    let _ ← curveGroup curveId
    fail .syscall
  let be := curveId ≥ 128
  let isG1 := curveId % 128 = curveBlsG1
  charge (if isG1 then 2100 else 3050)
  let inSz := if isG1 then 48 else 96
  let bytes ← readBytes (← ld pointAddr 1 inSz) inSz
  match if isG1 then Crypto.Bls12381.g1Decompress bytes be else Crypto.Bls12381.g2Decompress bytes be with
  | none => setR0 1
  | some res =>
    let [out] ← translateMut [{ vaddr := resultAddr, align := 1, sz := 2 * inSz, isSlice := false }]
      | fail .syscall
    writeSlice out res
    setR0 0

/-- Curve id of the BLS12-381 pairing, little endian. -/
def curveBls : Nat := 4

/-- `sol_curve_pairing_map`: the product of the pairings of up to 8 pairs
of BLS12-381 points, as an element of the target group (576 bytes). -/
def curvePairingMap : Syscall := fun curveId numPairs g1Addr g2Addr resultAddr => do
  if !(curveId < 256 && curveId % 128 = curveBls) then fail .syscall
  let be := curveId ≥ 128
  charge (satAdd 25445 (satMul 13023 (numPairs - 1)))
  let g1s ← readSlice (← sliceLd g1Addr 1 (satMul 96 numPairs)) (satMul 96 numPairs)
  let g2s ← readSlice (← sliceLd g2Addr 1 (satMul 192 numPairs)) (satMul 192 numPairs)
  match Crypto.Bls12381.pairingMap g1s g2s numPairs be with
  | none => setR0 1
  | some res =>
    let [out] ← translateMut [{ vaddr := resultAddr, align := 1, sz := 576, isSlice := false }]
      | fail .syscall
    writeSlice out res
    setR0 0

end Svm.Sys
