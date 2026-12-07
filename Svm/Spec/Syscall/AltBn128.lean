import Svm.Spec.Syscall.Ctx
import Svm.Spec.Crypto.Bn254

/-!
# BN254 syscalls

Models: Firedancer `fd_vm_syscall_sol_alt_bn128_group_op`,
`fd_vm_syscall_sol_alt_bn128_compression`
(`src/flamenco/vm/syscall/fd_vm_syscall_crypto.c`) and the byte-level
functions of `src/ballet/bn254/fd_bn254.c`.
Agave: `syscalls/src/lib.rs` (`SyscallAltBn128`,
`SyscallAltBn128Compression`), `solana-bn254`.

Addition and scalar multiplication in `G1` and `G2`, the pairing check,
and point compression, in the encodings of EIP-196/197 (big endian) and of
arkworks (SIMD-0284 little endian, selected by bit 7 of the operation).
SIMD-0129 reports invalid curve input in `r0` (1); a bad memory address
still faults the syscall.

Mainnet baseline: `alt_bn128_little_endian` and
`enable_alt_bn128_g2_syscalls` are assumed active.
-/

namespace Svm.Sys

open Crypto (Weierstrass Fp)
open Crypto.Bn254

namespace Bn

/-- Flag bits in the top byte of an encoded field element. -/
def flagInf : Nat := 0x40
def flagNeg : Nat := 0x80

/-- A field element or scalar: 32 bytes in the given endianness. -/
def toNat (b : ByteArray) (be : Bool) : Nat := Bytes.decodeNat be b
def ofNat (n : Nat) (be : Bool) : ByteArray := Bytes.encodeNat be 32 n

def topByte (b : ByteArray) (be : Bool) : Nat := (b.get! (if be then 0 else b.size - 1)).toNat

/-- A canonical field element after optionally masking the two flag bits. -/
private def fp (b : ByteArray) (be mask : Bool) : Option (Fp p) :=
  let n := toNat b be
  Fp.ofCanonical? p (if mask then n % 2 ^ 254 else n)

/-- The flags are on the imaginary part, which comes first in big endian. -/
private def fp2 (b : ByteArray) (be mask : Bool) : Option Fp2 := do
  let lo := b.extract 0 32
  let hi := b.extract 32 64
  let c0 ← fp (if be then hi else lo) be false
  let c1 ← fp (if be then lo else hi) be mask
  return ⟨c0, c1⟩

def fp2Bytes (a : Fp2) (be : Bool) : ByteArray :=
  let re := ofNat a.c0.val be
  let im := ofNat a.c1.val be
  if be then im ++ re else re ++ im

private def g1Encoding (be : Bool) : Weierstrass.Encoding (Fp p) :=
  ⟨32, (fp · be ·), fun x => ofNat x.val be, g1Curve, Fp.sqrt3Mod4, Fp.isLargest⟩

private def g2Encoding (be : Bool) : Weierstrass.Encoding Fp2 :=
  ⟨64, (fp2 · be ·), (fp2Bytes · be), g2Curve, Crypto.PairingTower.Fp2.sqrt,
    Crypto.PairingTower.Fp2.isLargest⟩

def allZero (b : ByteArray) : Bool := b.data.all (· == 0)

private def flagged (enc : Weierstrass.Encoding F) (b : ByteArray) (be : Bool) : Option (F × Bool × Bool) := do
  let top := topByte b be
  let isInf := top &&& flagInf ≠ 0
  let isNeg := top &&& flagNeg ≠ 0
  guard (!(isInf && isNeg))
  return (← enc.read b true, isInf, isNeg)

/-- All zeros or the infinity flag give the point at infinity. Compression
accepts raw coordinates before the curve-equation check. -/
private def raw (enc : Weierstrass.Encoding F) (b : ByteArray) (be : Bool) : Option (Weierstrass.Point F) := do
  if allZero b then return none
  let x ← enc.read (b.extract 0 enc.width) false
  let (y, isInf, _) ← flagged enc (b.extract enc.width (2 * enc.width)) be
  return if isInf then none else some (x, y)

private def onCurve [Add F] [Mul F] [BEq F] (enc : Weierstrass.Encoding F)
    (b : ByteArray) (be : Bool) : Option (Weierstrass.Point F) := do
  let pt ← raw enc b be
  guard (pt.all fun (x, y) => enc.curve.onCurve x y)
  return pt

def g1 (b : ByteArray) (be : Bool) : Option G1 := onCurve (g1Encoding be) b be
def g2OnCurveOnly (b : ByteArray) (be : Bool) : Option G2 := onCurve (g2Encoding be) b be

/-- Firedancer `fd_bn254_g2_frombytes_check_subgroup`. -/
def g2 (b : ByteArray) (be : Bool) : Option G2 := do
  let pt ← g2OnCurveOnly b be
  guard (g2InSubgroup pt)
  return pt

private def serialize (enc : Weierstrass.Encoding F) : Weierstrass.Point F → ByteArray
  | none => zeros (2 * enc.width)
  | some (x, y) => enc.write x ++ enc.write y

def g1Bytes (pt : G1) (be : Bool) := serialize (g1Encoding be) pt
def g2Bytes (pt : G2) (be : Bool) := serialize (g2Encoding be) pt

/-- Bytes with a flag set in the top byte. -/
def withFlag (b : ByteArray) (be : Bool) (flag : Nat) : ByteArray :=
  let i := if be then 0 else b.size - 1
  b.set! i (b.get! i ||| UInt8.ofNat flag)

/-- Zero padding to `n` bytes. -/
def pad (b : ByteArray) (n : Nat) : ByteArray := b ++ zeros (n - b.size)

/-- Firedancer `fd_bn254_g1_add_syscall`. -/
def g1Add (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size > 128 || (!be && input.size ≠ 128) then none
  let buf := pad input 128
  let a ← g1 (buf.extract 0 64) be
  let b ← g1 (buf.extract 64 128) be
  return g1Bytes (Crypto.Bn254.g1Add a b) be

/-- SIMD-0222: the G1 multiplication input is at most 96 bytes (not 128).
The SIMD-0284 little-endian encoding requires all 96 bytes. -/
def g1Mul (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size > 96 || (!be && input.size ≠ 96) then none
  let buf := pad input 96
  let a ← g1 (buf.extract 0 64) be
  return g1Bytes (Crypto.Bn254.g1Mul (toNat (buf.extract 64 96) be) a) be

/-- SIMD-0302: G2 addition only checks the twist equation; scalar
multiplication below also checks subgroup membership. -/
def g2Add (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size ≠ 256 then none
  let a ← g2OnCurveOnly (input.extract 0 128) be
  let b ← g2OnCurveOnly (input.extract 128 256) be
  return g2Bytes (Crypto.Bn254.g2Add a b) be

/-- Firedancer `fd_bn254_g2_scalar_mul_syscall`. -/
def g2Mul (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size ≠ 160 then none
  let a ← g2 (input.extract 0 128) be
  return g2Bytes (Crypto.Bn254.g2Mul (toNat (input.extract 128 160) be) a) be

/-- SIMD-0334: only whole 192-byte pairs may be passed.
`fd_bn254_pairing_is_one_syscall`: 1 if the product of the
pairings of the (G1, G2) pairs is one, else 0, as a 256-bit number. -/
def pairing (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size % 192 ≠ 0 then none
  let pairs ← (List.range (input.size / 192)).mapM fun i => do
    let a ← g1 (input.extract (192 * i) (192 * i + 64)) be
    let b ← g2 (input.extract (192 * i + 64) (192 * i + 192)) be
    pure (a, b)
  return ofNat (if pairingProductIsOne pairs then 1 else 0) be

/-- Compression keeps the infinity flag of the uncompressed input. -/
private def compress (enc : Weierstrass.Encoding F) (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size ≠ 2 * enc.width then none
  match ← raw enc input be with
  | none =>
    let flag := topByte (input.extract enc.width input.size) be &&& flagInf
    return withFlag (zeros enc.width) be flag
  | some (x, y) =>
    let bytes := enc.write x
    return if enc.sign y then withFlag bytes be flagNeg else bytes

private def decompress [Add F] [Mul F] [Neg F] (enc : Weierstrass.Encoding F)
    (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size ≠ enc.width then none
  if allZero input then return zeros (2 * enc.width)
  let (x, isInf, isNeg) ← flagged enc input be
  if isInf then return zeros (2 * enc.width)
  let y ← enc.liftX x isNeg
  return enc.write x ++ enc.write y

def g1Compress (input : ByteArray) (be : Bool) := compress (g1Encoding be) input be
def g1Decompress (input : ByteArray) (be : Bool) := decompress (g1Encoding be) input be
def g2Compress (input : ByteArray) (be : Bool) := compress (g2Encoding be) input be
def g2Decompress (input : ByteArray) (be : Bool) := decompress (g2Encoding be) input be

end Bn

/-- A syscall that reads a byte slice and writes a fixed-size result, with
soft failure. -/
def bnSyscall (cost outSz : Nat) (f : ByteArray → Option ByteArray) (inputAddr inputSz resultAddr : Nat) :
    SysM Unit := do
  charge cost
  let [out] ← translateMut [{ vaddr := resultAddr, align := 1, sz := outSz, isSlice := true }]
    | fail .syscall
  let input ← readSlice (← sliceLd inputAddr 1 inputSz) inputSz
  match f input with
  | some bytes =>
    writeSlice out bytes
    setR0 0
  | none => setR0 1

/-- `sol_alt_bn128_group_op`.  Operations: 0 add and 2 multiply in `G1`,
3 pairing check, 4 add and 6 multiply in `G2`; bit 7 selects little
endian. -/
def altBn128GroupOp : Syscall := fun op inputAddr inputSz resultAddr _ => do
  if op ≥ 256 then fail .syscall
  let be := op < 128
  match op % 128 with
  | 0 => bnSyscall 334 64 (Bn.g1Add · be) inputAddr inputSz resultAddr
  | 2 => bnSyscall 3840 64 (Bn.g1Mul · be) inputAddr inputSz resultAddr
  | 4 => bnSyscall 535 128 (Bn.g2Add · be) inputAddr inputSz resultAddr
  | 6 => bnSyscall 15670 128 (Bn.g2Mul · be) inputAddr inputSz resultAddr
  | 3 =>
    let cost := satAdd (satAdd (36364 + hashBaseCostBn + 32) (satMul 12121 (inputSz / 192 - 1))) inputSz
    bnSyscall cost 32 (Bn.pairing · be) inputAddr inputSz resultAddr
  | _ => fail .syscall
where
  /-- `FD_VM_SHA256_BASE_COST`, part of the pairing cost. -/
  hashBaseCostBn : Nat := 85

/-- `sol_alt_bn128_compression`.  Operations: 0 compress and 1 decompress
in `G1`, 2 and 3 in `G2`; bit 7 selects little endian. -/
def altBn128Compression : Syscall := fun op inputAddr inputSz resultAddr _ => do
  if op ≥ 256 then fail .syscall
  let be := op < 128
  match op % 128 with
  | 0 => bnSyscall (30 + syscallBaseCost) 32 (Bn.g1Compress · be) inputAddr inputSz resultAddr
  | 1 => bnSyscall (398 + syscallBaseCost) 64 (Bn.g1Decompress · be) inputAddr inputSz resultAddr
  | 2 => bnSyscall (86 + syscallBaseCost) 64 (Bn.g2Compress · be) inputAddr inputSz resultAddr
  | 3 => bnSyscall (13610 + syscallBaseCost) 128 (Bn.g2Decompress · be) inputAddr inputSz resultAddr
  | _ => fail .syscall

end Svm.Sys
