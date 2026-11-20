import Svm.Spec
import Std.Tactic.BVDecide

/-!
# Basic facts about the interpreter

How `step` and `run` unfold, and why `run`'s fuel is always sufficient.
-/

namespace Svm

theorem step_zero {p : Program} {s : VmState} (h : s.cu = 0) :
    step p s = .fault .exceededMaxInstructions s := by
  unfold step; split
  · rfl
  · omega

/-- With a unit to spend and a decodable instruction at pc, a step is the
execution of that instruction. -/
theorem step_exec {p : Program} {s : VmState} {c : Nat} {i : Instr}
    (hcu : s.cu = c + 1) (hi : p.instrAt s.pc = some i) :
    step p s = (exec p s.toMachine i).withCu s.toMachine c := by
  unfold step; split
  · omega
  · rename_i cu hcu'
    have : cu = c := by omega
    subst this
    unfold Program.instrAt at hi
    cases ht : p.text[s.pc]? with
    | none => simp [ht] at hi
    | some w => simp [ht] at hi; simp [hi]

/-- Without a decodable instruction at pc a step faults. -/
theorem step_no_instr {p : Program} {s : VmState} (hi : p.instrAt s.pc = none) :
    ∃ f s', step p s = .fault f s' := by
  unfold step; split
  · exact ⟨_, _, rfl⟩
  · unfold Program.instrAt at hi
    cases ht : p.text[s.pc]? with
    | none => exact ⟨_, _, rfl⟩
    | some w => simp [ht] at hi; simp [hi]

/-- A step that continues has consumed exactly one compute unit. -/
theorem step_next_cu {p : Program} {s s' : VmState} (h : step p s = .next s') :
    s'.cu + 1 = s.cu := by
  unfold step at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i i _
        cases he : exec p s.toMachine i <;> simp [he, ExecResult.withCu] at h
        subst h; simp; omega

theorem step_syscall_cu {p : Program} {s s' : VmState} {k : U32}
    (h : step p s = .syscall k s') : s'.cu + 1 = s.cu := by
  unfold step at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i i _
        cases he : exec p s.toMachine i <;> simp [he, ExecResult.withCu] at h
        obtain ⟨_, rfl⟩ := h; simp; omega

/-- Any fuel above the compute units left gives the same result as `run`. -/
theorem runFuel_eq_run {σ : Type} (p : Program) (h : SyscallHandler σ) :
    ∀ (fuel : Nat) (s : VmState) (env : σ), s.cu < fuel →
      runFuel p h fuel s env = run p h s env := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    intro s env hs
    cases fuel with
    | zero => omega
    | succ fuel =>
      show runFuel p h (fuel + 1) s env = runFuel p h (s.cu + 1) s env
      unfold runFuel
      cases hst : step p s with
      | next s' =>
        have := step_next_cu hst
        simp only []
        rw [ih fuel (by omega) s' env (by omega)]
        have h2 : s.cu = s'.cu + 1 := by omega
        rw [h2]; rfl
      | exit s' => rfl
      | fault f s' => rfl
      | syscall k s' =>
        have := step_syscall_cu hst
        simp only []
        cases hh : h k s' env with
        | error f s'' env' | gap _ s'' env' => rfl
        | ok s'' env' =>
          simp only []
          have hlt : ({ s'' with cu := min s''.cu s'.cu } : VmState).cu < fuel := by
            show min s''.cu s'.cu < fuel; omega
          have hlt' : ({ s'' with cu := min s''.cu s'.cu } : VmState).cu < s.cu := by
            show min s''.cu s'.cu < s.cu; omega
          rw [ih fuel (by omega) _ env' hlt, ih s.cu (by omega) _ env' hlt']

/-- A continuing step can be peeled off a run. -/
theorem run_next {σ : Type} {p : Program} {h : SyscallHandler σ} {s s' : VmState} {env : σ}
    (hst : step p s = .next s') : run p h s env = run p h s' env := by
  have hcu := step_next_cu hst
  show runFuel p h (s.cu + 1) s env = _
  unfold runFuel
  simp only [hst]
  exact runFuel_eq_run p h _ _ _ (by omega)

theorem run_exit {σ : Type} {p : Program} {h : SyscallHandler σ} {s s' : VmState} {env : σ}
    (hst : step p s = .exit s') : run p h s env = .exit s' env := by
  show runFuel p h (s.cu + 1) s env = _
  unfold runFuel
  simp only [hst]

theorem run_fault {σ : Type} {p : Program} {h : SyscallHandler σ} {s s' : VmState} {env : σ}
    {f : Fault} (hst : step p s = .fault f s') : run p h s env = .fault f s' env := by
  show runFuel p h (s.cu + 1) s env = _
  unfold runFuel
  simp only [hst]

/-- sBPF v2 zero-extends the 32-bit ALU results (SIMD-0174).  `mov` is the
exception by design: `mov32 reg` is the explicit sign extension.  (`mul` is
excluded because its legacy 32-bit form sign-extends; it does not decode in
v2.) -/
theorem aluEval_v2_w32_upper_zero (op : AluOp) (isImm : Bool) (d s x : U64)
    (hmul : op ≠ .mul) (hmov : op ≠ .mov)
    (h : aluEval .v2 .w32 op isImm d s = .ok x) : x >>> 32 = 0 := by
  have he : SbpfVersion.v2.explicitSignExtensionOfResults = true := rfl
  have hs : SbpfVersion.v2.swapSubRegImmOperands = true := rfl
  cases op <;> first
    | exact absurd rfl hmul
    | exact absurd rfl hmov
    | (cases isImm <;>
        simp only [aluEval, he, hs, pure, Except.pure, ↓reduceIte, Bool.false_eq_true] at h <;>
        (try split at h) <;> cases h <;> clear he hs hmul hmov <;>
        simp only [zx32, lo32] <;> bv_decide)

end Svm
