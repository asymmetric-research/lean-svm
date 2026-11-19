import Refinement.Memory
import Svm.Spec.Sbpf.Vm

set_option autoImplicit false

/-! Translation of the immutable program and the decoded instructions used by
the pinned v0 image. Instruction coverage is a decidable property of the text
section, independent of the accounts, machine state and execution result. -/
namespace Svm.VMRefinement

def version : SbpfVersion → ProofVM.SbpfVersion
  | .v0 => .v0 | .v1 => .v1 | .v2 => .v2 | .v3 => .v3 | .v4 => .v4

def program (p : Program) : ProofVM.Program :=
  { version := version p.version, text := p.text.map UInt64.toBitVec, entryPc := p.entryPc,
    textOff := p.textOff, isCalldest := p.isCalldest, isSyscall := fun k => p.isSyscall (UInt32.ofBitVec k),
    vasAdjust := p.vasAdjust }

def aluOp : AluOp → ProofVM.AluOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div
  | .or => .or | .and => .and | .lsh => .lsh | .rsh => .rsh
  | .mod => .mod | .xor => .xor | .mov => .mov | .arsh => .arsh

def condition : Cond → ProofVM.Cond
  | .eq => .eq | .gt => .gt | .ge => .ge | .set => .set | .ne => .ne
  | .sgt => .sgt | .sge => .sge | .lt => .lt | .le => .le | .slt => .slt | .sle => .sle

def memSize : MemSz → ProofVM.MemSz
  | .b => .b | .h => .h | .w => .w | .q => .q

def operand : Operand → ProofVM.Operand
  | .reg r => .reg r | .imm v => .imm v.toBitVec

def instruction : Instr → Option ProofVM.Instr
  | .alu .w64 op d s => some (.alu .w64 (aluOp op) d (operand s))
  | .neg .w64 d => some (.neg .w64 d)
  | .lddw d imm => some (.lddw d imm.toBitVec)
  | .ja off => some (.ja off.toBitVec)
  | .jmp .w64 c d s off => some (.jmp .w64 (condition c) d (operand s) off.toBitVec)
  | .load sz d s off => some (.load (memSize sz) d s off.toBitVec)
  | .store sz d off s => some (.store (memSize sz) d off.toBitVec (operand s))
  | .call r imm => some (.call r imm.toBitVec)
  | .callx d s imm => some (.callx d s imm.toBitVec)
  | .exit => some .exit
  | _ => none

/-- Both decoders agree on every executable word, including operand values.
A word which faults at fetch has no continuation in a successful run. -/
def wordAgrees (w : U64) : Bool :=
  match decode .v0 (RawInstr.ofWord w) with
  | none => true
  | some i => match instruction i with
    | none => false
    | some j => ProofVM.decode .v0 (ProofVM.RawInstr.ofWord w.toBitVec) == some j

theorem fetch {p : Program} (v0 : p.version = .v0) (covered : p.text.all wordAgrees = true)
    {pc : Nat} {i : Instr} (got : p.instrAt pc = some i) :
    ∃ j, instruction i = some j ∧ (program p).instrAt pc = some j := by
  unfold Program.instrAt at got
  obtain ⟨w, atPc, dec⟩ := Option.bind_eq_some_iff.mp got
  rw [v0] at dec
  have good := Array.all_eq_true_iff_forall_mem.mp covered w (Array.mem_of_getElem? atPc)
  simp only [wordAgrees, dec] at good
  cases enc : instruction i with
  | none => simp [enc] at good
  | some j =>
    simp [enc] at good
    exact ⟨j, rfl, by simp [ProofVM.Program.instrAt, program, atPc, v0, version, good]⟩

theorem rawImm (w : U64) : (ProofVM.RawInstr.ofWord w.toBitVec).imm = (RawInstr.ofWord w).imm.toBitVec := by
  rw [ProofVM.RawInstr.ofWord_eq_ofWordFast]
  rfl

private theorem signed_shift (d s : U64) :
    (d.toInt64 >>> (s % 64).toInt64).toUInt64.toBitVec = d.toBitVec.sshiftRight (s.toNat % 64) := by
  have mask (v : BitVec 64) : (v % 64).smod 64 = v % 64 := by
    have positive : (v % 64).msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by
      change 2 * (v.toNat % 64) < 2^64; omega)
    rw [BitVec.smod_eq, positive]
    change (v % 64) % 64 = v % 64
    apply BitVec.eq_of_toNat_eq
    exact Nat.mod_mod _ _
  simp only [Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight, UInt64.toBitVec_toInt64,
    UInt64.toBitVec_mod, BitVec.sshiftRight_eq']
  change d.toBitVec.sshiftRight ((s.toBitVec % 64).smod 64).toNat = _
  rw [mask]; rfl

theorem alu (op : AluOp) (imm : Bool) (d s : U64) :
    (aluEval .v0 .w64 op imm d s).toOption.map UInt64.toBitVec =
      (ProofVM.aluEval .v0 .w64 (aluOp op) imm d.toBitVec s.toBitVec).toOption := by
  cases op <;> cases imm <;> first
    | (unfold aluEval ProofVM.aluEval
       by_cases h : s = 0
       · subst s; rfl
       · have hn : s.toBitVec ≠ (0 : BitVec 64) := fun e => h (UInt64.toBitVec_inj.mp e)
         simp only [beq_iff_eq, h, hn, ite_false]
         rfl)
    | rfl
    | (apply congrArg some; apply signed_shift)
    | (apply congrArg some
       first
       | change d.toBitVec <<< ((s.toNat % 64) % 64) = d.toBitVec <<< (s.toNat % 64)
       | change d.toBitVec >>> ((s.toNat % 64) % 64) = d.toBitVec >>> (s.toNat % 64)
       rw [Nat.mod_mod])

theorem cond (c : Cond) (x y : U64) :
    c.eval x y = (condition c).eval x.toBitVec y.toBitVec := by
  cases c <;> rfl

theorem sign16 (off : U16) : (sx16 off).toBitVec = off.toBitVec.signExtend 64 := by rfl
theorem sign32 (imm : U32) : (sx32 imm).toBitVec = imm.toBitVec.signExtend 64 := by rfl
theorem zero32 (imm : U32) : (zx32 imm).toBitVec = imm.toBitVec.setWidth 64 := by rfl

end Svm.VMRefinement
