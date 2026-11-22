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

open Crypto.Bn254

namespace Bn

/-- Flag bits in the top byte of an encoded field element. -/
def flagInf : Nat := 0x40
def flagNeg : Nat := 0x80

def toNat (b : ByteArray) (be : Bool) : Nat :=
  if be then b.foldl (fun acc x => acc * 256 + x.toNat) 0 else loadLE b 0 b.size

def ofNat (n : Nat) (be : Bool) : ByteArray :=
  let le := ByteArray.mk ((Array.range 32).map fun i => UInt8.ofNat (n / 256 ^ i % 256))
  if be then ByteArray.mk le.data.reverse else le

def topByte (b : ByteArray) (be : Bool) : Nat := (b.get! (if be then 0 else b.size - 1)).toNat

/-- Firedancer `fd_bn254_fp_frombytes_nm`: a field element below `p`, with
the infinity and sign flags if the encoding carries them (not both). -/
def fp (b : ByteArray) (be flags : Bool) : Option (Nat × Bool × Bool) :=
  let top := topByte b be
  let isInf := flags && top &&& flagInf ≠ 0
  let isNeg := flags && top &&& flagNeg ≠ 0
  if isInf && isNeg then none
  else
    let n := if flags then toNat b be % 2 ^ 254 else toNat b be
    if n ≥ p then none else some (n, isInf, isNeg)

/-- Firedancer `fd_bn254_fp2_frombytes_nm`: the flags are on the imaginary
part, which comes first in big endian. -/
def fp2 (b : ByteArray) (be flags : Bool) : Option (Fp2 × Bool × Bool) := do
  let lo := b.extract 0 32
  let hi := b.extract 32 64
  let (c0, _, _) ← fp (if be then hi else lo) be false
  let (c1, isInf, isNeg) ← fp (if be then lo else hi) be flags
  return (⟨c0, c1⟩, isInf, isNeg)

def fp2Bytes (a : Fp2) (be : Bool) : ByteArray :=
  if be then ofNat a.c1 be ++ ofNat a.c0 be else ofNat a.c0 be ++ ofNat a.c1 be

def allZero (b : ByteArray) : Bool := b.data.all (· == 0)

/-- Firedancer `fd_bn254_g1_frombytes_internal`: coordinates below `p`;
all zeros or the infinity flag give the point at infinity.  The curve
equation is not checked. -/
def g1Raw (b : ByteArray) (be : Bool) : Option G1 :=
  if allZero b then some none
  else do
    let (x, _, _) ← fp (b.extract 0 32) be false
    let (y, isInf, _) ← fp (b.extract 32 64) be true
    return if isInf then none else some (x, y)

/-- Firedancer `fd_bn254_g1_frombytes_check_subgroup`. -/
def g1 (b : ByteArray) (be : Bool) : Option G1 := do
  match ← g1Raw b be with
  | none => some none
  | some (x, y) => if g1OnCurve x y then some (some (x, y)) else none

def g1Bytes (pt : G1) (be : Bool) : ByteArray :=
  match pt with
  | none => zeros 64
  | some (x, y) => ofNat x be ++ ofNat y be

def g2Raw (b : ByteArray) (be : Bool) : Option G2 :=
  if allZero b then some none
  else do
    let (x, _, _) ← fp2 (b.extract 0 64) be false
    let (y, isInf, _) ← fp2 (b.extract 64 128) be true
    return if isInf then none else some (x, y)

/-- Firedancer `fd_bn254_g2_frombytes_check_eq_only`. -/
def g2OnCurveOnly (b : ByteArray) (be : Bool) : Option G2 := do
  match ← g2Raw b be with
  | none => some none
  | some (x, y) => if g2OnCurve x y then some (some (x, y)) else none

/-- Firedancer `fd_bn254_g2_frombytes_check_subgroup`. -/
def g2 (b : ByteArray) (be : Bool) : Option G2 := do
  let pt ← g2OnCurveOnly b be
  if g2InSubgroup pt then some pt else none

def g2Bytes (pt : G2) (be : Bool) : ByteArray :=
  match pt with
  | none => zeros 128
  | some (x, y) => fp2Bytes x be ++ fp2Bytes y be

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

/-- Firedancer `fd_bn254_g1_compress`: the x coordinate with the sign of y
as a flag.  The point is not checked to be on the curve. -/
def g1Compress (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size ≠ 64 then none
  match ← g1Raw input be with
  | none => return withFlag (zeros 32) be (topByte (input.extract 32 64) be &&& flagInf)
  | some (x, y) => return if fIsLargest y then withFlag (ofNat x be) be flagNeg else ofNat x be

/-- Firedancer `fd_bn254_g1_decompress`. -/
def g1Decompress (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size ≠ 32 then none
  if allZero input then return zeros 64
  let (x, isInf, isNeg) ← fp input be true
  if isInf then return zeros 64
  let y ← fsqrt (fadd (fmul (fmul x x) x) g1B)
  let y := if isNeg != fIsLargest y then fneg y else y
  return ofNat x be ++ ofNat y be

/-- Firedancer `fd_bn254_g2_compress`. -/
def g2Compress (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size ≠ 128 then none
  match ← g2Raw input be with
  | none => return withFlag (zeros 64) be (topByte (input.extract 64 128) be &&& flagInf)
  | some (x, y) => return if y.isLargest then withFlag (fp2Bytes x be) be flagNeg else fp2Bytes x be

/-- Firedancer `fd_bn254_g2_decompress`. -/
def g2Decompress (input : ByteArray) (be : Bool) : Option ByteArray := do
  if input.size ≠ 64 then none
  if allZero input then return zeros 128
  let (x, isInf, isNeg) ← fp2 input be true
  if isInf then return zeros 128
  let y ← (((x.mul x).mul x).add g2B).sqrt
  let y := if isNeg != y.isLargest then y.neg else y
  return fp2Bytes x be ++ fp2Bytes y be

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
