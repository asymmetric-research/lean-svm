import Refinement.Execution
import Refinement.Syscalls

set_option autoImplicit false

/-! A successful run of the word VM induces a trace in the bitvector model.
The number of instructions and the final machine are preserved across syscalls. -/
namespace Svm.VMRefinement

theorem trace {p : Program} (v0 : p.version = .v0) (code : p.text.all wordAgrees = true)
    {e : SysEnv} {n : Nat} {m last : Machine} (ran : ExitsInS p e n m last) :
    ProofVM.ExitsInS (program p) (env e) n (machine m) (machine last) := by
  have agree {m : Machine} {i : Instr} {j : ProofVM.Instr} {x : ExecResult}
      (known : instruction i = some j) (he : Svm.exec p m i = x) :
      ContinuesAs (ProofVM.exec (program p) (machine m) j) x := he ▸ execute v0 m known
  induction ran with
  | exit hi he =>
    obtain ⟨j, known, atPc⟩ := fetch v0 code hi
    exact .exit atPc (agree known he)
  | next hi he _ ih =>
    obtain ⟨j, known, atPc⟩ := fetch v0 code hi
    exact .next atPc (agree known he) ih
  | sys hi he effect _ ih =>
    obtain ⟨j, known, atPc⟩ := fetch v0 code hi
    exact .sys atPc (agree known he) (syscall effect) ih

theorem run_exit {p : Program} (v0 : p.version = .v0) (code : p.text.all wordAgrees = true)
    {f : FeatureSet} {invoke : Invoker} {s last : VmState} {ctx final : InvokeCtx}
    (ran : run p (syscallHandler f p.memCfg invoke) s ctx = .exit last final) :
    ∃ n, ProofVM.ExitsInS (program p) (env (envOf p.memCfg ctx)) n (machine s.toMachine) (machine last.toMachine) := by
  obtain ⟨n, steps⟩ := run_exit_exitsInS_executor f p.memCfg invoke s.cu s.toMachine ctx last final ran
  exact ⟨n, trace v0 code steps⟩

end Svm.VMRefinement
