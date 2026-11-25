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

/-- The syscall selector, including byte order only where the ABI permits it. -/
inductive Curve where
  | edwards | ristretto
  | blsPairing (be : Bool) | blsG1 (be : Bool) | blsG2 (be : Bool) | secp256r1 (be : Bool)

def Curve.decode : Nat → Option Curve
  | 0 => some .edwards
  | 1 => some .ristretto
  | id => do
    guard (id < 256)
    let be := decide (id ≥ 128)
    match id % 128 with
    | 4 => some (.blsPairing be)
    | 5 => some (.blsG1 be)
    | 6 => some (.blsG2 be)
    | 7 => some (.secp256r1 be)
    | _ => none

inductive GroupOp where
  | add | sub | mul
  deriving BEq

def GroupOp.decode : Nat → Option GroupOp
  | 0 => some .add
  | 1 => some .sub
  | 2 => some .mul
  | _ => none

structure CurveCosts where
  validate : Nat
  add : Nat
  sub : Nat
  mul : Nat

def CurveCosts.groupOp (c : CurveCosts) : GroupOp → Nat
  | .add => c.add
  | .sub => c.sub
  | .mul => c.mul

/-- The base charge covers the first item (and is charged even for an empty batch). -/
structure BatchCost where
  base : Nat
  incr : Nat

def BatchCost.forCount (c : BatchCost) (n : Nat) := satAdd c.base (satMul c.incr (n - 1))

structure Multiscalar where
  cost : BatchCost
  identity : ByteArray
  run : ByteArray → ByteArray → Nat → Option ByteArray

structure Decompression where
  cost : Nat
  inputSize : Nat
  run : ByteArray → Option ByteArray

/-- The point operations and prices for one curve in its caller-selected byte order. -/
structure CurveGroup where
  pointSize : Nat
  costs : CurveCosts
  validate : ByteArray → Bool
  applyOp : GroupOp → ByteArray → ByteArray → Option ByteArray
  msm : Option Multiscalar := none
  decompress : Option Decompression := none

private def msm25519 (decode : ByteArray → Option Point) (encode : Point → ByteArray)
    (scalars points : ByteArray) (len : Nat) : Option ByteArray := do
  let item (b : ByteArray) (i : Nat) := b.extract (32 * i) (32 * (i + 1))
  let indices := List.range len
  guard (indices.all fun i => scalarCanonical (item scalars i))
  let sum ← indices.foldlM (init := Point.identity) fun acc i => do
    let pt ← decode (item points i)
    return acc.add (Point.mul (loadLE (item scalars i) 0 32) pt)
  return encode sum

private def group25519 (decode : ByteArray → Option Point) (encode : Point → ByteArray)
    (costs : CurveCosts) (msmCost : BatchCost) (identity : ByteArray) : CurveGroup where
  pointSize := 32
  costs := costs
  validate := fun bytes => (decode bytes).isSome
  applyOp := fun op left right => do
    match op with
    | .mul =>
      guard (scalarCanonical left)
      return encode (Point.mul (loadLE left 0 32) (← decode right))
    | .add | .sub =>
      let a ← decode left
      let b ← decode right
      return encode (a.add (if op == .add then b else b.neg))
  msm := some ⟨msmCost, identity, msm25519 decode encode⟩

/-- Addition and subtraction take any points on the curve. Multiplication and
validation require subgroup membership; the scalar must be below the group order. -/
private structure BlsPointOps (P : Type) where
  decode : ByteArray → Bool → Option P
  checked : ByteArray → Bool → Option P
  encode : P → Bool → ByteArray
  add : P → P → P
  neg : P → P
  mul : Nat → P → P
  decompress : ByteArray → Bool → Option ByteArray

private def BlsPointOps.group (g : BlsPointOps P) (be : Bool) (size : Nat) (costs : CurveCosts)
    (decompressCost : Nat) : CurveGroup where
  pointSize := size
  costs := costs
  validate := fun bytes => (g.checked bytes be).isSome
  applyOp := fun op left right => do
    match op with
    | .mul =>
      let pt ← g.checked right be
      let k ← Crypto.Bls12381.scalarIn left be
      return g.encode (g.mul k pt) be
    | .add | .sub =>
      let a ← g.decode left be
      let b ← g.decode right be
      return g.encode (g.add a (if op == .add then b else g.neg b)) be
  decompress := some ⟨decompressCost, size / 2, (g.decompress · be)⟩

open Crypto.Bls12381 in
private def Curve.group? : Curve → Option CurveGroup
  | .edwards => some (group25519 Crypto.Ed25519.decompress compress {validate := 159, add := 473, sub := 475, mul := 2177}
      ⟨2273, 758⟩ (Bytes.le 32 1))
  | .ristretto => some (group25519 Ristretto.decode Ristretto.encode {validate := 169, add := 521, sub := 519, mul := 2208}
      ⟨2303, 788⟩ (zeros 32))
  | .blsG1 be =>
    let g : BlsPointOps G1 := ⟨g1In, g1InChecked, g1Out, g1Add, g1Neg, g1Mul, g1Decompress⟩
    some (g.group be 96 {validate := 1565, add := 128, sub := 129, mul := 4627} (decompressCost := 2100))
  | .blsG2 be =>
    let g : BlsPointOps G2 := ⟨g2In, g2InChecked, g2Out, g2Add, g2Neg, g2Mul, g2Decompress⟩
    some (g.group be 192 {validate := 1968, add := 203, sub := 204, mul := 8255} (decompressCost := 3050))
  | .secp256r1 be => some {
      pointSize := 64, costs := {validate := 20, add := 520, sub := 520, mul := 9000}
      validate := (Crypto.Secp256r1.validate · be)
      applyOp := fun op a b => match op with
        | .add => Crypto.Secp256r1.add a b be
        | .sub => Crypto.Secp256r1.sub a b be
        | .mul => Crypto.Secp256r1.mul a b be
      msm := some ⟨⟨9000, 3800⟩, zeros 64, (Crypto.Secp256r1.msm · · · be)⟩
      decompress := some ⟨610, 33, (Crypto.Secp256r1.decompress · be)⟩ }
  | .blsPairing _ => none

private def blsPairingCost : BatchCost := ⟨25445, 13023⟩

/-- Decode and gate the selector before charging or translating any point. -/
def curveGroup (id : Nat) : SysM CurveGroup := do
  let some curve := Curve.decode id | fail .syscall
  if let .secp256r1 _ := curve then
    if !(← getCtx).features.active .secp256r1_syscall_enabled then fail .syscall
  let some g := curve.group? | fail .syscall
  return g

/-- Invalid encodings soft-fail without touching the output address. Empty
MSM uses a plain store; other successful calls use `FD_VM_TRANSLATE_MUT`. -/
def writeCurveResult (addr size : Nat) (result : Option ByteArray) (plainStore : Bool := false) : SysM Unit := do
  let some bytes := result | setR0 1
  let out ← if plainStore then some <$> st addr 1 size else do
    let [out] ← translateMut [{ vaddr := addr, align := 1, sz := size, isSlice := false }] | fail .syscall
    pure out
  writeSlice out bytes
  setR0 0

def readCurveBytes (addr size : Nat) : SysM ByteArray := do
  readBytes (← ld addr 1 size) size

/-- `sol_curve_validate_point`: r0 = 0 if the bytes encode a point. -/
def curveValidatePoint : Syscall := fun id addr _ _ _ => do
  let g ← curveGroup id
  charge g.costs.validate
  setR0 (if g.validate (← readCurveBytes addr g.pointSize) then 0 else 1)

/-- `sol_curve_group_op`: for multiplication the left operand is a scalar. -/
def curveGroupOp : Syscall := fun id opId leftAddr rightAddr resultAddr => do
  let g ← curveGroup id
  let some op := GroupOp.decode opId | fail .syscall
  charge (g.costs.groupOp op)
  let left ← readCurveBytes leftAddr (if op == .mul then 32 else g.pointSize)
  let right ← readCurveBytes rightAddr g.pointSize
  writeCurveResult resultAddr g.pointSize (g.applyOp op left right)

/-- Most points a multiscalar multiplication takes. -/
def msmMaxPoints : Nat := 512

def curveMultiscalarMul : Syscall := fun id scalarsAddr pointsAddr len resultAddr => do
  if len > msmMaxPoints then fail .syscall
  let g ← curveGroup id
  let some msm := g.msm | fail .syscall
  charge (msm.cost.forCount len)
  if len = 0 then writeCurveResult resultAddr g.pointSize (some msm.identity) (plainStore := true)
  else
    let scalars ← readCurveBytes scalarsAddr (len * 32)
    let points ← readCurveBytes pointsAddr (len * g.pointSize)
    writeCurveResult resultAddr g.pointSize (msm.run scalars points len)

def curveDecompress : Syscall := fun id pointAddr resultAddr _ _ => do
  let g ← curveGroup id
  let some dec := g.decompress | fail .syscall
  charge dec.cost
  let bytes ← readCurveBytes pointAddr dec.inputSize
  writeCurveResult resultAddr g.pointSize (dec.run bytes)

/-- `sol_curve_pairing_map`: product of up to eight BLS12-381 pairs, as twelve Fp coefficients. -/
def curvePairingMap : Syscall := fun id numPairs g1Addr g2Addr resultAddr => do
  let some (.blsPairing be) := Curve.decode id | fail .syscall
  charge (blsPairingCost.forCount numPairs)
  let g1Size := satMul 96 numPairs
  let g2Size := satMul 192 numPairs
  let g1s ← readSlice (← sliceLd g1Addr 1 g1Size) g1Size
  let g2s ← readSlice (← sliceLd g2Addr 1 g2Size) g2Size
  writeCurveResult resultAddr 576 (Crypto.Bls12381.pairingMap g1s g2s numPairs be)

end Svm.Sys
