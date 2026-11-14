import Svm.Proof

/-!
# Example: a branchy halving routine and its one-shift replacement

`halveRef` computes `r0 = r1 / 2` the long way: it tests the low bit,
subtracts it if set, then divides.  `halveOpt` shifts.  The theorem says
`halveOpt` refines `halveRef`: same result and memory, never more compute
units.  The reference clobbers r3 and takes 6 or 7 instructions depending
on the input; neither is observable beyond the unit count.
-/

namespace Svm.Examples

def mkProgram (text : Array U64) : Program :=
  { version := .v0, text, entryPc := 0, textOff := 0
    isCalldest := fun _ => false, isSyscall := fun _ => false, vasAdjust := false }

@[sbpf] theorem mkProgram_version (text : Array U64) : (mkProgram text).version = .v0 := rfl

/--
    0: mov64 r0, r1
    1: mov64 r3, r1
    2: and64 r3, 1
    3: jeq   r3, 0, +1
    4: sub64 r0, 1
    5: div64 r0, 2
    6: exit
-/
def halveRef : Program :=
  mkProgram #[0x10bf#64, 0x13bf#64, 0x100000357#64, 0x10315#64, 0x100000017#64,
              0x200000037#64, 0x95#64]

/--
    0: mov64 r0, r1
    1: rsh64 r0, 1
    2: exit
-/
def halveOpt : Program :=
  mkProgram #[0x10bf#64, 0x100000077#64, 0x95#64]

@[sbpf] theorem halveRef_version : halveRef.version = .v0 := rfl
@[sbpf] theorem halveOpt_version : halveOpt.version = .v0 := rfl

theorem ref_0 : halveRef.instrAt 0 = some (.alu .w64 .mov 0 (.reg 1)) := by decide
theorem ref_1 : halveRef.instrAt 1 = some (.alu .w64 .mov 3 (.reg 1)) := by decide
theorem ref_2 : halveRef.instrAt 2 = some (.alu .w64 .and 3 (.imm 1)) := by decide
theorem ref_3 : halveRef.instrAt 3 = some (.jmp .w64 .eq 3 (.imm 0) 1) := by decide
theorem ref_4 : halveRef.instrAt 4 = some (.alu .w64 .sub 0 (.imm 1)) := by decide
theorem ref_5 : halveRef.instrAt 5 = some (.alu .w64 .div 0 (.imm 2)) := by decide
theorem ref_6 : halveRef.instrAt 6 = some .exit := by decide

theorem opt_0 : halveOpt.instrAt 0 = some (.alu .w64 .mov 0 (.reg 1)) := by decide
theorem opt_1 : halveOpt.instrAt 1 = some (.alu .w64 .rsh 0 (.imm 1)) := by decide
theorem opt_2 : halveOpt.instrAt 2 = some .exit := by decide

/-- Entry condition: at the first instruction, in the outermost frame. -/
def AtEntry (m : Machine) : Prop := m.pc = 0 ∧ m.frames = []

theorem halveOpt_exits (m : Machine) (h : AtEntry m) :
    ∃ m', ExitsIn halveOpt 3 m m' ∧ m'.getReg 0 = m.getReg 1 >>> 1 ∧ m'.mem = m.mem := by
  obtain ⟨hpc, hfr⟩ := h
  refine ⟨?m', ?hx, ?hr, ?hm⟩
  case hx =>
    sbpf_next opt_0
    sbpf_next opt_1
    sbpf_exit opt_2
  case hr => simp [sbpf]
  case hm => simp [sbpf]

theorem halveRef_exits (m : Machine) (h : AtEntry m) :
    ∃ n m', ExitsIn halveRef n m m' ∧ 3 ≤ n ∧ m'.getReg 0 = m.getReg 1 >>> 1 ∧
      m'.mem = m.mem := by
  obtain ⟨hpc, hfr⟩ := h
  by_cases hb : m.getReg 1 &&& 1#64 = 0#64
  · -- even input: the subtraction is skipped
    refine ⟨6, ?m', ?hx, by omega, ?hr, ?hm⟩
    case hx =>
      sbpf_next ref_0
      sbpf_next ref_1
      sbpf_next ref_2
      sbpf_next ref_3
      sbpf_next ref_5
      sbpf_exit ref_6
    case hr => simp [sbpf]; bv_decide
    case hm => simp [sbpf]
  · -- odd input
    refine ⟨7, ?m₇, ?hx₇, by omega, ?hr₇, ?hm₇⟩
    case hx₇ =>
      sbpf_next ref_0
      sbpf_next ref_1
      sbpf_next ref_2
      sbpf_next ref_3
      sbpf_next ref_4
      sbpf_next ref_5
      sbpf_exit ref_6
    case hr₇ => simp [sbpf]; bv_decide
    case hm₇ => simp [sbpf]

/-- The shift is a drop-in replacement for the reference routine. -/
theorem halveOpt_refines : Refines AtEntry halveRef halveOpt := by
  apply refines_of_exits (fun _ => rfl)
  intro m hm
  obtain ⟨n₁, m₁, hx₁, hn, hr₁, hm₁⟩ := halveRef_exits m hm
  obtain ⟨m₂, hx₂, hr₂, hm₂⟩ := halveOpt_exits m hm
  exact ⟨n₁, m₁, 3, m₂, hx₁, hx₂, hn, by rw [hr₁, hr₂], by rw [hm₁, hm₂]⟩

end Svm.Examples
