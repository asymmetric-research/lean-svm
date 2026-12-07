import Svm.Proof.SyscallTrace

/-! A program's decoded calls bound the effects its syscall handler can have
on host state. This also covers indirect internal jumps and arbitrary input. -/
namespace Svm

/-- Inspect every decoded direct call in the program, including calls in
unreachable code. Only registered keys can reach the syscall handler. -/
def Program.callsOnly (p : Program) (allow : U32 → Bool) : Bool :=
  p.text.all fun w => match decode p.version (RawInstr.ofWord w) with
    | some (.call _ k) => !p.isSyscall k || allow k
    | _ => true

private theorem exec_syscall_origin {p : Program} {m next : Machine} {i : Instr} {k : U32}
    (h : exec p m i = .syscall k next) : ∃ src, i = .call src k ∧ p.isSyscall k = true := by
  cases i <;> simp only [exec] at h
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨_, rfl, by assumption⟩)

theorem Program.callsOnly_step {p : Program} {allow : U32 → Bool} (checked : p.callsOnly allow = true)
    {s after : VmState} {k : U32} (ran : step p s = .syscall k after) : allow k = true := by
  cases cu : s.cu with
  | zero => rw [step_zero cu] at ran; contradiction
  | succ n =>
    cases found : p.instrAt s.pc with
    | none => obtain ⟨_, _, bad⟩ := step_no_instr (s := s) found; rw [bad] at ran; contradiction
    | some i =>
      rw [step_exec cu found] at ran
      cases h : exec p s.toMachine i <;> simp only [h, ExecResult.withCu] at ran
      all_goals try contradiction
      cases ran
      obtain ⟨src, rfl, registered⟩ := exec_syscall_origin h
      obtain ⟨word, atPC, decoded⟩ := Option.bind_eq_some_iff.mp found
      have := Array.all_eq_true_iff_forall_mem.mp checked word (Array.mem_of_getElem? atPC)
      simpa [decoded, registered] using this

/-- An observation of the host survives the entire metered run if every
syscall the program can reach preserves it on return. -/
theorem Program.run_exit_observe {σ α : Type} {p : Program} {h : SyscallHandler σ}
    {allow : U32 → Bool} (calls : p.callsOnly allow = true) (observe : σ → α)
    (keeps : ∀ k s e s' e', allow k = true → h k s e = .exit s' e' → observe e' = observe e)
    {s last : VmState} {e finish : σ} (ran : run p h s e = .exit last finish) :
    observe finish = observe e := by
  suffices ∀ fuel s e, runFuel p h fuel s e = .exit last finish → observe finish = observe e by
    exact this _ _ _ ran
  intro fuel
  induction fuel with
  | zero => intro s e bad; cases bad
  | succ fuel ih =>
    intro s e ok
    unfold runFuel at ok
    split at ok
    · exact ih _ _ ok
    · cases ok; rfl
    · cases ok
    · rename_i k s' step_
      rcases handler : h k s' e with ⟨_ | ⟨⟩, s'', e'⟩ <;> rw [handler] at ok
      · cases ok
      · exact (ih _ _ ok).trans (keeps _ _ _ _ _ (callsOnly_step calls step_) handler)

end Svm
