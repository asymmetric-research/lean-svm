import Svm.Spec.Sbpf.Instr
import Svm.Spec.Sbpf.Fault

/-!
# Arithmetic, logic and comparison semantics

Pure functions on machine words; no VM state.  Each case mirrors one handler
in Firedancer `src/flamenco/vm/fd_vm_interp_core.c` (named by opcode in the
comments).  Agave: `anza-xyz/sbpf` `src/interpreter.rs`.

Division by a zero *immediate* is rejected by the verifier and is undefined
behaviour in the C handler; here it faults with `divideByZero` like the
register form.
-/

namespace Svm

/-- Legacy ALU class.  `d` is the destination register value, `s` the second
operand as a 64-bit value (register, or sign-extended immediate). `isImm`
only matters for `sub` and 32-bit `mov`. -/
def aluEval (v : SbpfVersion) (w : Width) (op : AluOp) (isImm : Bool) (d s : U64) :
    Except Fault U64 :=
  match w with
  | .w64 =>
    match op with
    | .add  => pure (d + s)                                         -- 0x07 0x0f
    | .sub  =>                                                      -- 0x17 0x1f
      pure (if isImm && v.swapSubRegImmOperands then s - d else d - s)
    | .mul  => pure (d * s)                                         -- 0x27depr 0x2fdepr
    | .div  => if s == 0 then throw .divideByZero else pure (d / s) -- 0x37depr 0x3fdepr
    | .or   => pure (d ||| s)                                       -- 0x47 0x4f
    | .and  => pure (d &&& s)                                       -- 0x57 0x5f
    | .lsh  => pure (d <<< (s % 64))                                -- 0x67 0x6f
    | .rsh  => pure (d >>> (s % 64))                                -- 0x77 0x7f
    | .mod  => if s == 0 then throw .divideByZero else pure (d % s) -- 0x97depr 0x9fdepr
    | .xor  => pure (d ^^^ s)                                       -- 0xa7 0xaf
    | .mov  => pure s                                               -- 0xb7 0xbf
    | .arsh => pure (d.toInt64 >>> (s % 64).toInt64).toUInt64       -- 0xc7 0xcf
  | .w32 =>
    let a := lo32 d
    let b := lo32 s
    -- SIMD-0174: v2 zero-extends 32-bit results, other versions sign-extend
    -- the results of add/sub.
    let ext (x : U32) : U64 := if v.explicitSignExtensionOfResults then zx32 x else sx32 x
    match op with
    | .add  => pure (ext (a + b))                                   -- 0x04 0x0c
    | .sub  =>                                                      -- 0x14 0x1c
      if isImm then
        pure (if v.swapSubRegImmOperands then zx32 (b - a) else sx32 (a - b))
      else pure (ext (a - b))
    | .mul  => pure (sx32 (a * b))                                  -- 0x24 0x2cdepr
    | .div  => if b == 0 then throw .divideByZero else pure (zx32 (a / b)) -- 0x34 0x3cdepr
    | .or   => pure (zx32 (a ||| b))                                -- 0x44 0x4c
    | .and  => pure (zx32 (a &&& b))                                -- 0x54 0x5c
    | .lsh  => pure (zx32 (a <<< (b % 32)))                         -- 0x64 0x6c
    | .rsh  => pure (zx32 (a >>> (b % 32)))                         -- 0x74 0x7c
    | .mod  => if b == 0 then throw .divideByZero else pure (zx32 (a % b)) -- 0x94 0x9cdepr
    | .xor  => pure (zx32 (a ^^^ b))                                -- 0xa4 0xac
    | .mov  =>                                                      -- 0xb4 0xbc
      pure (if !isImm && v.explicitSignExtensionOfResults then sx32 b else zx32 b)
    | .arsh => pure (zx32 (a.toInt32 >>> (b % 32).toInt32).toUInt32) -- 0xc4 0xcc

/-- 0x84 (32-bit) and 0x87depr (64-bit). -/
def negEval (w : Width) (d : U64) : U64 :=
  match w with
  | .w32 => zx32 (-(lo32 d))
  | .w64 => -d

/-- PQR class.  `ss` is the second operand with a sign-extended immediate,
`sz` with a zero-extended immediate (they coincide for a register operand).
Unsigned 64-bit forms use `sz`, everything else `ss`. -/
def pqrEval (w : Width) (op : PqrOp) (d ss sz : U64) : Except Fault U64 :=
  match w with
  | .w64 =>
    match op with
    | .lmul  => pure (d * ss)                                          -- 0x96 0x9e
    | .uhmul => pure (umulHi d sz)                                     -- 0x36 0x3e
    | .udiv  => if sz == 0 then throw .divideByZero else pure (d / sz) -- 0x56 0x5e
    | .urem  => if sz == 0 then throw .divideByZero else pure (d % sz) -- 0x76 0x7e
    | .shmul => pure (smulHi d ss)                                     -- 0xb6 0xbe
    | .sdiv  =>                                                        -- 0xd6 0xde
      if ss == 0 then throw .divideByZero
      else if d == 0x8000000000000000 && ss == 0xFFFFFFFFFFFFFFFF then throw .divideOverflow
      else pure (d.toInt64 / ss.toInt64).toUInt64
    | .srem  =>                                                        -- 0xf6 0xfe
      if ss == 0 then throw .divideByZero
      else if d == 0x8000000000000000 && ss == 0xFFFFFFFFFFFFFFFF then throw .divideOverflow
      else pure (d.toInt64 % ss.toInt64).toUInt64
  | .w32 =>
    let a := lo32 d
    let b := lo32 ss
    match op with
    | .lmul  => pure (zx32 (a * b))                                          -- 0x86 0x8e
    | .udiv  => if b == 0 then throw .divideByZero else pure (zx32 (a / b))  -- 0x46 0x4e
    | .urem  => if b == 0 then throw .divideByZero else pure (zx32 (a % b))  -- 0x66 0x6e
    | .sdiv  =>                                                              -- 0xc6 0xce
      if b == 0 then throw .divideByZero
      else if a == 0x80000000 && b == 0xFFFFFFFF then throw .divideOverflow
      else pure (zx32 (a.toInt32 / b.toInt32).toUInt32)
    | .srem  =>                                                              -- 0xe6 0xee
      if b == 0 then throw .divideByZero
      else if a == 0x80000000 && b == 0xFFFFFFFF then throw .divideOverflow
      else pure (zx32 (a.toInt32 % b.toInt32).toUInt32)
    -- No 32-bit high-multiply opcodes exist; `decode` never produces these.
    | .uhmul | .shmul => throw .unsupportedInstruction

/-- 0xd4 (`big = false`) and 0xdc (`big = true`). -/
def endianEval (big : Bool) (bits : U32) (d : U64) : Except Fault U64 :=
  match bits.toNat with
  | 16 => pure (if big then bswap16 d.toUInt16 else d.toUInt16).toUInt64
  | 32 => pure (if big then bswap32 d.toUInt32 else d.toUInt32).toUInt64
  | 64 => pure (if big then bswap64 d else d)
  | _  => throw .invalidInstruction

/-- Jump conditions on 64-bit operands. -/
def Cond.eval (c : Cond) (a b : U64) : Bool :=
  match c with
  | .eq  => a == b
  | .gt  => b < a
  | .ge  => b ≤ a
  | .set => (a &&& b) != 0
  | .ne  => a != b
  | .sgt => b.toInt64 < a.toInt64
  | .sge => b.toInt64 ≤ a.toInt64
  | .lt  => a < b
  | .le  => a ≤ b
  | .slt => a.toInt64 < b.toInt64
  | .sle => a.toInt64 ≤ b.toInt64

/-- Jump conditions on 32-bit operands. -/
def Cond.eval32 (c : Cond) (a b : U32) : Bool :=
  match c with
  | .eq  => a == b
  | .gt  => b < a
  | .ge  => b ≤ a
  | .set => (a &&& b) != 0
  | .ne  => a != b
  | .sgt => b.toInt32 < a.toInt32
  | .sge => b.toInt32 ≤ a.toInt32
  | .lt  => a < b
  | .le  => a ≤ b
  | .slt => a.toInt32 < b.toInt32
  | .sle => a.toInt32 ≤ b.toInt32

end Svm
