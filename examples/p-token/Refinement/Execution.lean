import Refinement.Machine

set_option autoImplicit false

/-! One successful instruction preserves the whole machine, including memory
regions and saved frames. A fault has no successor in a successful run. -/
namespace Svm.VMRefinement

def ContinuesAs (old : ProofVM.ExecResult) : ExecResult → Prop
  | .next m => old = .next (machine m)
  | .exit m => old = .exit (machine m)
  | .syscall k m => old = .syscall k.toBitVec (machine m)
  | .fault _ => True

private theorem call_target (v : U64) (offset : Nat) :
    ((v &&& 0xffffffff) - UInt64.ofNat offset).toNat / 8 =
      (BitVec.ofNat 64 (v.toBitVec.toNat % 2^32) - BitVec.ofNat 64 offset).toNat / 8 := by
  have lo : (v &&& 0xffffffff).toBitVec = BitVec.ofNat 64 (v.toBitVec.toNat % 2^32) := by
    rw [← low]; exact (BitVec.ofNat_toNat 64 (v &&& 0xffffffff).toBitVec).symm
  change ((v &&& 0xffffffff).toBitVec - BitVec.ofNat 64 offset).toNat / 8 = _
  rw [lo]

private theorem call_next (p : Program) (m : Machine) (pc : Nat) :
    ContinuesAs
      (match ProofVM.pushFrame (program p) (machine m) with
       | .ok next => .next (next.setPc pc) | .error f => .fault f)
      (match pushFrame p m with
       | .ok next => .next (next.setPc pc) | .error f => .fault f) := by
  cases h : pushFrame p m with
  | error f => trivial
  | ok m' => rw [push h]; rfl

private theorem call0 (p : Program) (m : Machine) (v0 : p.version = .v0) (src : Reg) (k : U32) :
    ContinuesAs (ProofVM.exec (program p) (machine m) (.call src k.toBitVec)) (Svm.exec p m (.call src k)) := by
  let target := (pchashInverse k).toNat
  have oldTarget : (ProofVM.pchashInverse k.toBitVec).toNat = target :=
    congrArg BitVec.toNat (pchash k).symm
  have oldSys : (program p).isSyscall k.toBitVec = p.isSyscall k := rfl
  have oldVersion : (program p).version.staticSyscalls = false := by simp [program, v0, version]; rfl
  have runtimeVersion : p.version.staticSyscalls = false := v0 ▸ rfl
  have sameEntry : (k.toBitVec = ProofVM.entrypointHash) = (k = entrypointHash) := propext UInt32.toBitVec_inj
  simp only [exec, ProofVM.exec, oldVersion, runtimeVersion, Bool.false_eq_true, ite_false, oldSys,
    sameEntry, oldTarget, show (program p).text.size = p.text.size by simp [program],
    show (program p).isCalldest = p.isCalldest from rfl, show (program p).entryPc = p.entryPc from rfl]
  by_cases sys : p.isSyscall k = true
  · rw [ite_eq_left sys, ite_eq_left sys]; rfl
  rw [ite_eq_right sys, ite_eq_right sys]
  by_cases first : k = entrypointHash
  · rw [ite_eq_left first, ite_eq_left first]; exact call_next p m _
  rw [ite_eq_right first, ite_eq_right first]
  by_cases invalid : target ≥ p.text.size ∨ (!p.isCalldest target) = true
  · rw [ite_eq_left invalid, ite_eq_left invalid]; trivial
  rw [ite_eq_right invalid, ite_eq_right invalid]
  exact call_next p m _

theorem execute {p : Program} (v0 : p.version = .v0)
    (m : Machine) {i : Instr} {j : ProofVM.Instr} (known : instruction i = some j) :
    ContinuesAs (ProofVM.exec (program p) (machine m) j) (Svm.exec p m i) := by
  have ov : (program p).version = .v0 := by simp [program, v0, version]
  cases i with
  | alu w op d src => as_aux_lemma =>
    cases w <;> simp only [instruction, Option.some.injEq, reduceCtorEq] at known
    subst j
    simp only [exec, ProofVM.exec, ov, v0, sx, isImm, reg]
    generalize he : aluEval .v0 .w64 op src.isImm (m.getReg d) (src.sx m) = e
    cases e with
    | error f => trivial
    | ok x =>
      have eq := alu op src.isImm (m.getReg d) (src.sx m)
      rw [he] at eq
      cases ho : ProofVM.aluEval .v0 .w64 (aluOp op) src.isImm (m.getReg d).toBitVec (src.sx m).toBitVec with
      | error f => rw [ho] at eq; cases eq
      | ok y =>
        rw [ho] at eq; obtain rfl := Option.some.inj eq
        simp only [ContinuesAs, advance, setReg]
  | neg w d => as_aux_lemma =>
    cases w <;> simp only [instruction, Option.some.injEq, reduceCtorEq] at known
    subst j
    simp only [exec, ProofVM.exec, reg, ContinuesAs, advance, setReg]
    rfl
  | lddw d imm => as_aux_lemma =>
    cases known
    simp only [exec, ProofVM.exec, show (machine m).pc = m.pc from rfl,
      show (program p).text = p.text.map UInt64.toBitVec from rfl, Array.getElem?_map]
    cases h : p.text[m.pc+1]? with
    | none => trivial
    | some w => simp only [Option.map_some, ContinuesAs, advance, setReg, rawImm]; rfl
  | load sz d src off => as_aux_lemma =>
    cases known
    let addr := m.getReg src + sx16 off
    have atAddr := translate m.mem p.memCfg addr sz.bytes false
    simp only [exec, ProofVM.exec, width, reg, memCfg]
    change ContinuesAs (match (memory m.mem).translate (config p.memCfg) addr.toBitVec sz.bytes false with
      | none => _ | some l => _) (match m.mem.translate p.memCfg addr sz.bytes false with | none => _ | some l => _)
    rw [← atAddr]
    cases h : m.mem.translate p.memCfg addr sz.bytes false with
    | none => trivial
    | some l => simp only [Option.map_some, ContinuesAs, advance, setReg, load]; rfl
  | store sz d off src => as_aux_lemma =>
    cases known
    let addr := m.getReg d + sx16 off
    let grown := m.mem.growForWrite p.memCfg addr sz.bytes
    have same := grow m.mem p.memCfg addr sz.bytes
    simp only [exec, ProofVM.exec, width, sx, reg, memCfg]
    change ContinuesAs (match ((memory m.mem).growForWrite (config p.memCfg) addr.toBitVec sz.bytes).translate
      (config p.memCfg) addr.toBitVec sz.bytes true with | none => _ | some l => _)
      (match grown.translate p.memCfg addr sz.bytes true with | none => _ | some l => _)
    rw [← same, ← translate grown p.memCfg addr sz.bytes true]
    cases h : grown.translate p.memCfg addr sz.bytes true with
    | none => trivial
    | some l => simp only [Option.map_some, ContinuesAs, advance, setMem, store]; rw [same]; rfl
  | ja off => as_aux_lemma =>
    cases known
    exact congrArg ProofVM.ExecResult.next (setPc m _).symm
  | jmp w c d src off => as_aux_lemma =>
    cases w <;> simp only [instruction, Option.some.injEq, reduceCtorEq] at known
    subst j
    simp only [exec, ProofVM.exec, reg, sx, ← cond]
    split <;> rfl
  | call src imm => cases known; exact call0 p m v0 src imm
  | callx d src imm => as_aux_lemma =>
    cases known
    cases h : pushFrame p m with
    | error f => simp only [exec, h]; trivial
    | ok m' =>
      simp only [exec, ProofVM.exec, h, push h, v0, ov, show SbpfVersion.v0.callxUsesSrcReg = false from rfl,
        show ProofVM.SbpfVersion.v0.callxUsesSrcReg = false from rfl,
        show SbpfVersion.v0.callxUsesDstReg = false from rfl, show ProofVM.SbpfVersion.v0.callxUsesDstReg = false from rfl,
        Bool.false_eq_true, ite_false, reg, high, call_target, show (program p).textOff = p.textOff from rfl,
        show imm.toBitVec.toNat = imm.toNat from rfl, show (program p).text.size = p.text.size by simp [program]]
      split <;> first | rfl | trivial
  | exit => as_aux_lemma =>
    cases known
    simp only [exec, ProofVM.exec, show (machine m).frames = m.frames.map frame from rfl]
    cases m.frames with
    | nil => rfl
    | cons f fs => simp only [List.map_cons, ContinuesAs, setPc, setFrames, setReg, frame]
  | pqr | hor64 | endian => cases known

end Svm.VMRefinement
