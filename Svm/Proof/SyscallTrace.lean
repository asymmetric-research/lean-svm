import Svm.Proof.Basic
import Svm.Proof.SyscallHandler

/-! Extract a syscall-aware trace from an actual, metered VM exit. Adapted
from the execution proof at ptoken commit 2f89efb. -/

namespace Svm

/-- A step that is a syscall: the handler decides how the run goes on. -/
theorem run_syscall {σ : Type} {p : Program} {h : SyscallHandler σ} {s s' : VmState} {env : σ}
    {k : U32} (hst : step p s = .syscall k s') :
    run p h s env =
      match h k s' env with
      | .ok s'' env' => run p h { s'' with cu := min s''.cu s'.cu } env'
      | .gap g s'' env' => .gap g { s'' with cu := min s''.cu s'.cu } env'
      | .error f s'' env' => .fault f { s'' with cu := min s''.cu s'.cu } env' := by
  have hcu := step_syscall_cu hst
  show runFuel p h (s.cu + 1) s env = _
  unfold runFuel
  simp only [hst]
  cases h k s' env with
  | ok s'' env' => exact runFuel_eq_run p h _ _ _ (by simp only; omega)
  | error _ _ _ | gap _ _ _ => rfl

/-- A run of the VM that exits is a run in the sense of `ExitsInS`, for any
syscall handler within `Sys`. -/
theorem run_exit_exitsInS {σ : Type} {p : Program} (h : SyscallHandler σ) (envOf : σ → SysEnv)
    (hh : h.Within envOf) :
    ∀ (c : Nat) (m : Machine) (env : σ) (s₁ : VmState) (env₁ : σ),
      run p h { m with cu := c } env = .exit s₁ env₁ →
        ∃ n, ExitsInS p (envOf env) n m s₁.toMachine := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro m env s₁ env₁ hr
    cases c with
    | zero =>
      rw [run_fault (step_zero rfl)] at hr
      cases hr
    | succ c =>
      cases hi : p.instrAt m.pc with
      | none =>
        obtain ⟨f, s', hf⟩ := step_no_instr (p := p) (s := { m with cu := c + 1 }) hi
        rw [run_fault hf] at hr
        cases hr
      | some i =>
        have hst : step p { m with cu := c + 1 } = (exec p m i).withCu m c := step_exec rfl hi
        cases he : exec p m i with
        | fault f =>
          rw [he] at hst
          rw [run_fault (show step p _ = .fault f { m with cu := c } from hst)] at hr
          cases hr
        | exit m' =>
          rw [he] at hst
          rw [run_exit (show step p _ = .exit { m' with cu := c } from hst)] at hr
          cases hr
          exact ⟨1, .exit hi he⟩
        | next m₁ =>
          rw [he] at hst
          rw [run_next (show step p _ = .next { m₁ with cu := c } from hst)] at hr
          obtain ⟨n, hx⟩ := ih c (by omega) m₁ env s₁ env₁ hr
          exact ⟨n + 1, .next hi he hx⟩
        | syscall k m₁ =>
          rw [he] at hst
          rw [run_syscall (show step p _ = .syscall k { m₁ with cu := c } from hst)] at hr
          cases hk : h k { m₁ with cu := c } env with
          | error _ _ _ | gap _ _ _ =>
            rw [hk] at hr
            cases hr
          | ok s'' env' =>
            rw [hk] at hr
            have hs : Sys k (envOf env) m₁ (envOf env') s''.toMachine := hh k _ env s'' env' hk
            obtain ⟨n, hx⟩ := ih (min s''.cu c) (by omega) s''.toMachine env' s₁ env₁ hr
            exact ⟨n + 1, .sys hi he hs hx⟩

/-- A run of the VM with the executor's syscalls that exits is a run in the
sense of `ExitsInS`, in the environment the executor's context stands for:
what is proved of every such run (`Preserves`, `OnSuccess`) holds of it. -/
theorem run_exit_exitsInS_executor {p : Program} (f : FeatureSet) (memCfg : MemCfg)
    (invoke : Invoker) (c : Nat) (m : Machine) (env : InvokeCtx) (s₁ : VmState)
    (env₁ : InvokeCtx)
    (h : run p (syscallHandler f memCfg invoke) { m with cu := c } env = .exit s₁ env₁) :
    ∃ n, ExitsInS p (envOf memCfg env) n m s₁.toMachine :=
  run_exit_exitsInS _ _ (syscallHandler_within f memCfg invoke) c m env s₁ env₁ h

end Svm
