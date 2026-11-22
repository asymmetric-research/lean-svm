import Svm.Proof.RegionSafety
import Svm.Spec.Sbpf.Vm

namespace Svm

private def execMem (m : Machine) : ExecResult → Memory
  | .next m' | .exit m' | .syscall _ m' => m'.mem
  | .fault _ => m.mem

private theorem frame_mem {p m m'} (h : pushFrame p m = .ok m') : m'.mem = m.mem := by
  unfold pushFrame at h; split at h <;> cases h; rfl

private theorem ite_result {α} (P : α → Prop) {c : Prop} [Decidable c] {x y : α}
    (left : P x) (right : P y) : P (if c then x else y) := by split <;> assumption

private theorem push_target (m : Machine) (p : Program) (pc : Nat) :
    (execMem m (match pushFrame p m with
      | .ok m' => .next (m'.setPc pc)
      | .error f => .fault f)).writePermissions = m.mem.writePermissions := by
  split
  · have eq := frame_mem (by assumption); exact congrArg Memory.writePermissions eq
  · rfl

private theorem exec_permissions (p : Program) (m : Machine) (i : Instr) :
    (execMem m (exec p m i)).writePermissions = m.mem.writePermissions := by
  cases i <;> simp only [exec]
  case call =>
    -- The target computation is irrelevant, even for hashed internal calls.
    let P (r : ExecResult) := (execMem m r).writePermissions = m.mem.writePermissions
    change P _
    repeat' first | apply ite_result P | exact push_target .. | rfl
  all_goals (repeat' split) <;> first
    | (have eq := frame_mem (by assumption); exact congrArg Memory.writePermissions eq)
    | exact (Memory.store_permissions ..).trans (Memory.growForWrite_permissions ..)
    | rfl

def StepResult.state : StepResult → VmState
  | .next s | .exit s | .syscall _ s | .fault _ s => s

/-- No opcode can grant itself write access to an input region. This also
covers faults and the VM state handed off to a syscall. -/
theorem step_permissions (p : Program) (s : VmState) :
    (step p s).state.mem.writePermissions = s.mem.writePermissions := by
  have attach (r : ExecResult) (cu : Nat) : (r.withCu s.toMachine cu).state.mem = execMem s.toMachine r := by
    cases r <;> rfl
  unfold step
  repeat' first | rfl | rw [attach] | exact exec_permissions .. | split

end Svm
