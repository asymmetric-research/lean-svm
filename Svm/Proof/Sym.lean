import Svm.Proof.Attr
import Svm.Proof.Exits

/-!
# Symbolic execution

Lemmas and tactics for stepping a concrete program over a symbolic machine
state.  The `sbpf` simp set normalises register reads through register
writes, tracks the pc, and unfolds the semantics of individual
instructions.

Usage: for each instruction of a program state a lemma

    theorem prog_3 : prog.instrAt 3 = some (.alu .w64 .add 0 (.reg 1)) := by decide

then build an `ExitsIn` derivation with `sbpf_next prog_3`, ...,
`sbpf_exit prog_9`.  Branches need a case split first; pass the deciding
hypothesis as an extra simp lemma: `sbpf_next prog_3 [h]`.
-/

namespace Svm

namespace Machine

@[sbpf] theorem getReg_setReg_same (m : Machine) (r : Reg) (x : U64) :
    (m.setReg r x).getReg r = x := by
  simp [getReg, setReg]

@[sbpf] theorem getReg_setReg_ne (m : Machine) {r r' : Reg} (x : U64) (h : r ≠ r') :
    (m.setReg r x).getReg r' = m.getReg r' := by
  have : r.val ≠ r'.val := fun e => h (Fin.ext e)
  simp [getReg, setReg, this]

@[sbpf] theorem setReg_pc (m : Machine) (r : Reg) (x : U64) : (m.setReg r x).pc = m.pc := rfl
@[sbpf] theorem setReg_frames (m : Machine) (r : Reg) (x : U64) :
    (m.setReg r x).frames = m.frames := rfl
@[sbpf] theorem setReg_mem (m : Machine) (r : Reg) (x : U64) : (m.setReg r x).mem = m.mem := rfl

@[sbpf] theorem setPc_pc (m : Machine) (pc : Nat) : (m.setPc pc).pc = pc := rfl
@[sbpf] theorem setPc_getReg (m : Machine) (pc : Nat) (r : Reg) :
    (m.setPc pc).getReg r = m.getReg r := rfl
@[sbpf] theorem setPc_frames (m : Machine) (pc : Nat) : (m.setPc pc).frames = m.frames := rfl
@[sbpf] theorem setPc_mem (m : Machine) (pc : Nat) : (m.setPc pc).mem = m.mem := rfl

@[sbpf] theorem setMem_pc (m : Machine) (x : Memory) : (m.setMem x).pc = m.pc := rfl
@[sbpf] theorem setMem_getReg (m : Machine) (x : Memory) (r : Reg) :
    (m.setMem x).getReg r = m.getReg r := rfl
@[sbpf] theorem setMem_frames (m : Machine) (x : Memory) : (m.setMem x).frames = m.frames := rfl
@[sbpf] theorem setMem_mem (m : Machine) (x : Memory) : (m.setMem x).mem = x := rfl

@[sbpf] theorem setFrames_pc (m : Machine) (x : List Frame) : (m.setFrames x).pc = m.pc := rfl
@[sbpf] theorem setFrames_getReg (m : Machine) (x : List Frame) (r : Reg) :
    (m.setFrames x).getReg r = m.getReg r := rfl
@[sbpf] theorem setFrames_frames (m : Machine) (x : List Frame) : (m.setFrames x).frames = x := rfl
@[sbpf] theorem setFrames_mem (m : Machine) (x : List Frame) : (m.setFrames x).mem = m.mem := rfl

@[sbpf] theorem advance_pc (m : Machine) (n : Nat) : (m.advance n).pc = m.pc + n := rfl
@[sbpf] theorem advance_getReg (m : Machine) (n : Nat) (r : Reg) :
    (m.advance n).getReg r = m.getReg r := rfl
@[sbpf] theorem advance_frames (m : Machine) (n : Nat) : (m.advance n).frames = m.frames := rfl
@[sbpf] theorem advance_mem (m : Machine) (n : Nat) : (m.advance n).mem = m.mem := rfl

end Machine

attribute [sbpf] SbpfVersion.manualStackFrameBump SbpfVersion.stackFrameGaps SbpfVersion.enablePqr
  SbpfVersion.explicitSignExtensionOfResults SbpfVersion.swapSubRegImmOperands
  SbpfVersion.disableNeg SbpfVersion.callxUsesSrcReg SbpfVersion.disableLddw SbpfVersion.disableLe
  SbpfVersion.moveMemoryIxClasses SbpfVersion.staticSyscalls SbpfVersion.stricterElfHeaders
  SbpfVersion.lowerRodataVaddr SbpfVersion.enableJmp32 SbpfVersion.callxUsesDstReg SbpfVersion.geV3

attribute [sbpf] exec aluEval negEval pqrEval signedDiv endianEval Cond.eval Cond.eval32 Cond.evalBy
  Operand.sx Operand.zx Operand.isImm jumpTarget lo32 pure Except.pure bind Except.bind

/-! Immediates and offsets are literals in a concrete program; their
extensions to 64 bits are evaluated, not unfolded. -/

open Lean Meta Simp in
dsimproc [sbpf] reduceSx32 (sx32 _) := fun e => do
  unless e.isAppOfArity ``sx32 1 do return .continue
  let some (n, _) ← getOfNatValue? e.appArg! ``UInt32 | return .continue
  return .done (toExpr (sx32 (UInt32.ofNat n)))

open Lean Meta Simp in
dsimproc [sbpf] reduceZx32 (zx32 _) := fun e => do
  unless e.isAppOfArity ``zx32 1 do return .continue
  let some (n, _) ← getOfNatValue? e.appArg! ``UInt32 | return .continue
  return .done (toExpr (zx32 (UInt32.ofNat n)))

open Lean Meta Simp in
dsimproc [sbpf] reduceSx16 (sx16 _) := fun e => do
  unless e.isAppOfArity ``sx16 1 do return .continue
  let some (n, _) ← getOfNatValue? e.appArg! ``UInt16 | return .continue
  return .done (toExpr (sx16 (UInt16.ofNat n)))

/-- `ExitsIn.next` with the pc as an explicit equation, so that the
instruction lemma fixes it. -/
theorem ExitsIn.next_at {p : Program} {m m₁ m' : Machine} {i : Instr} {n pc : Nat}
    (hpc : m.pc = pc) (hi : p.instrAt pc = some i) (he : exec p m i = .next m₁)
    (rest : ExitsIn p n m₁ m') : ExitsIn p (n + 1) m m' :=
  .next (hpc ▸ hi) he rest

theorem ExitsIn.exit_at {p : Program} {m m' : Machine} {i : Instr} {pc : Nat}
    (hpc : m.pc = pc) (hi : p.instrAt pc = some i) (he : exec p m i = .exit m') :
    ExitsIn p 1 m m' :=
  .exit (hpc ▸ hi) he

/-- Execute the instruction named by the lemma `h` and continue. -/
syntax "sbpf_next " term (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| sbpf_next $h) =>
    `(tactic| refine ExitsIn.next_at (by simp [sbpf, *]) $h (by simp [sbpf, *] <;> rfl) ?_)
  | `(tactic| sbpf_next $h [$ls,*]) =>
    `(tactic| refine ExitsIn.next_at (by simp [sbpf, *, $[$ls:term],*]) $h
        (by simp [sbpf, *, $[$ls:term],*] <;> rfl) ?_)

/-- Execute the final `exit` named by the lemma `h`. -/
syntax "sbpf_exit " term : tactic
macro_rules
  | `(tactic| sbpf_exit $h) =>
    `(tactic| refine ExitsIn.exit_at (by simp [sbpf, *]) $h (by simp [sbpf, *] <;> rfl))

end Svm
