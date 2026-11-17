import Svm.Spec.Basic
import Svm.Spec.Sbpf.Version

/-!
# sBPF instructions

`RawInstr` is the 64-bit instruction word split into fields, exactly as
Firedancer's `fd_vm_instr_{opcode,dst,src,offset,imm}`
(`src/flamenco/vm/fd_vm_private.h`).

`Instr` is the decoded, version-independent form that the semantics and
proofs work on.  Which opcode maps to which `Instr` depends on the sBPF
version and is defined in `Decode.lean`.
-/

namespace Svm

/-- Register index.  The encoding has 4 bits, so 16 values exist even though
only r0-r10 pass verification. -/
abbrev Reg := Fin 16

structure RawInstr where
  opc : U8
  dst : Reg
  src : Reg
  off : U16
  imm : U32
  deriving DecidableEq, Repr

namespace RawInstr

/-- Split an instruction word (little-endian u64 of the 8 instruction bytes). -/
def ofWord (w : U64) : RawInstr where
  opc := w.extractLsb' 0 8
  dst := ⟨(w.toNat / 2 ^ 8) % 16, Nat.mod_lt _ (by decide)⟩
  src := ⟨(w.toNat / 2 ^ 12) % 16, Nat.mod_lt _ (by decide)⟩
  off := w.extractLsb' 16 16
  imm := w.extractLsb' 32 32

/-! `ofWord` is compiled to shifts on a machine word.  The definition above
stays the specification; `ofWord_eq_ofWordFast` makes the compiler use
`ofWordFast`. -/

def ofWordFast (w : U64) : RawInstr :=
  let x := UInt64.ofBitVec w
  { opc := x.toUInt8.toBitVec
    dst := ⟨((x >>> 8) &&& 15).toNat, by
      have : ((x >>> 8) &&& 15).toNat ≤ (15 : UInt64).toNat := by
        rw [UInt64.toNat_and]; exact Nat.and_le_right
      exact Nat.lt_of_le_of_lt this (by decide)⟩
    src := ⟨((x >>> 12) &&& 15).toNat, by
      have : ((x >>> 12) &&& 15).toNat ≤ (15 : UInt64).toNat := by
        rw [UInt64.toNat_and]; exact Nat.and_le_right
      exact Nat.lt_of_le_of_lt this (by decide)⟩
    off := (x >>> 16).toUInt16.toBitVec
    imm := (x >>> 32).toUInt32.toBitVec }

@[csimp] theorem ofWord_eq_ofWordFast : @ofWord = @ofWordFast := by
  funext w
  simp only [ofWord, ofWordFast, RawInstr.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_setWidth, hi]
  · apply Fin.ext
    show (w.toNat / 2 ^ 8) % 16 = ((UInt64.ofBitVec w >>> 8) &&& 15).toNat
    have e : ((UInt64.ofBitVec w >>> 8) &&& 15).toNat = (w.toNat >>> 8) &&& (2 ^ 4 - 1) := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight]; rfl
    rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  · apply Fin.ext
    show (w.toNat / 2 ^ 12) % 16 = ((UInt64.ofBitVec w >>> 12) &&& 15).toNat
    have e : ((UInt64.ofBitVec w >>> 12) &&& 15).toNat = (w.toNat >>> 12) &&& (2 ^ 4 - 1) := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight]; rfl
    rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_setWidth, hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_setWidth, hi]

/-- Firedancer: `fd_vm_instr`. -/
def toWord (r : RawInstr) : U64 :=
  BitVec.ofNat 64
    (r.opc.toNat + r.dst.val * 2 ^ 8 + r.src.val * 2 ^ 12 + r.off.toNat * 2 ^ 16
      + r.imm.toNat * 2 ^ 32)

end RawInstr

inductive Width where
  | w32 | w64
  deriving DecidableEq, Repr

/-- Second operand of an ALU / jump / store instruction. -/
inductive Operand where
  | reg (r : Reg)
  | imm (i : U32)
  deriving DecidableEq, Repr

/-- Legacy ALU class (everything that is not PQR). -/
inductive AluOp where
  | add | sub | mul | div | or | and | lsh | rsh | mod | xor | mov | arsh
  deriving DecidableEq, Repr

/-- Product / quotient / remainder class (SIMD-0174, sBPF v2 only). -/
inductive PqrOp where
  | lmul | uhmul | udiv | urem | shmul | sdiv | srem
  deriving DecidableEq, Repr

inductive Cond where
  | eq | gt | ge | set | ne | sgt | sge | lt | le | slt | sle
  deriving DecidableEq, Repr

inductive MemSz where
  | b | h | w | q
  deriving DecidableEq, Repr

def MemSz.bytes : MemSz → Nat
  | .b => 1 | .h => 2 | .w => 4 | .q => 8

inductive Instr where
  | alu (w : Width) (op : AluOp) (dst : Reg) (src : Operand)
  | neg (w : Width) (dst : Reg)
  /-- `decode` only produces `uhmul` / `shmul` at `w64`. -/
  | pqr (w : Width) (op : PqrOp) (dst : Reg) (src : Operand)
  | hor64 (dst : Reg) (imm : U32)
  /-- First word of a two-word load; the high half is the `imm` of the
  following word. -/
  | lddw (dst : Reg) (immLo : U32)
  | endian (big : Bool) (dst : Reg) (bits : U32)
  | load (sz : MemSz) (dst src : Reg) (off : U16)
  | store (sz : MemSz) (dst : Reg) (off : U16) (src : Operand)
  | ja (off : U16)
  | jmp (w : Width) (c : Cond) (dst : Reg) (src : Operand) (off : U16)
  /-- Opcode 0x85: syscall or internal call, disambiguated at execution. -/
  | call (src : Reg) (imm : U32)
  /-- Opcode 0x8d: which field names the target register is version-gated. -/
  | callx (dst src : Reg) (imm : U32)
  | exit
  deriving DecidableEq, Repr

end Svm
