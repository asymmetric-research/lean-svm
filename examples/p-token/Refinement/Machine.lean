import Refinement.Instruction

set_option autoImplicit false

/-! Registers, call frames and program metadata seen by a translated instruction. -/
namespace Svm.VMRefinement

def frame (f : Frame) : ProofVM.Frame :=
  ⟨f.r6.toBitVec, f.r7.toBitVec, f.r8.toBitVec, f.r9.toBitVec, f.r10.toBitVec, f.pc⟩

def machine (m : Machine) : ProofVM.Machine :=
  ⟨m.reg.map UInt64.toBitVec, m.pc, m.frames.map frame, memory m.mem⟩

theorem reg (m : Machine) (r : Reg) : (machine m).getReg r = (m.getReg r).toBitVec := by
  simp [machine, Machine.getReg, ProofVM.Machine.getReg]

theorem setReg (m : Machine) (r : Reg) (v : U64) :
    machine (m.setReg r v) = (machine m).setReg r v.toBitVec := by
  simp [machine, Machine.setReg, ProofVM.Machine.setReg, Vector.map_set]

theorem setPc (m : Machine) (pc : Nat) :
    machine (m.setPc pc) = (machine m).setPc pc := rfl

theorem setMem (m : Machine) (mem : Memory) :
    machine (m.setMem mem) = (machine m).setMem (memory mem) := rfl

theorem setFrames (m : Machine) (fs : List Frame) :
    machine (m.setFrames fs) = (machine m).setFrames (fs.map frame) := rfl

theorem advance (m : Machine) (n : Nat) :
    machine (m.advance n) = (machine m).advance n := rfl

theorem sx (o : Operand) (m : Machine) : (operand o).sx (machine m) = (o.sx m).toBitVec := by
  cases o with
  | reg r => exact reg m r
  | imm i => rfl

theorem isImm (o : Operand) : (operand o).isImm = o.isImm := by cases o <;> rfl

theorem width (s : MemSz) : (memSize s).bytes = s.bytes := by cases s <;> rfl

theorem memCfg (p : Program) : (program p).memCfg = config p.memCfg := by
  obtain ⟨v, _⟩ := p; cases v <;> rfl

theorem stackBump (p : Program) : (program p).stackBump = p.stackBump := by
  obtain ⟨v, _⟩ := p; cases v <;> rfl

theorem jump (pc : Nat) (off : U16) : jumpTarget pc off = ProofVM.jumpTarget pc off.toBitVec := rfl

theorem pchash (h : U32) : (pchashInverse h).toBitVec = ProofVM.pchashInverse h.toBitVec := by
  rfl

theorem push {p : Program} {m next : Machine} (ok : pushFrame p m = .ok next) :
    ProofVM.pushFrame (program p) (machine m) = .ok (machine next) := by
  unfold pushFrame at ok
  split at ok
  · cases ok
  · rename_i short
    cases ok
    simp only [ProofVM.pushFrame, show (machine m).frames.length = m.frames.length by simp [machine],
      show ProofVM.maxCallDepth = maxCallDepth from rfl, short, ite_false, stackBump, reg, pure, Except.pure]
    rw [setReg, setFrames]
    rfl

end Svm.VMRefinement
