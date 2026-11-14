import Svm.Spec.Basic
import Svm.Spec.Runtime.InstrError

/-!
# VM faults

Models: Firedancer `FD_VM_ERR_EBPF_*` (`src/flamenco/vm/fd_vm_base.h`), the
halt labels at the end of `fd_vm_interp_core.c`, and the error kinds
syscalls report (`FD_VM_ERR_FOR_LOG_{EBPF,SYSCALL,INSTR}`).
Agave: `anza-xyz/sbpf` `EbpfError`, `solana_program_runtime` syscall errors.

Whether a run faults and the compute units it leaves are consensus
relevant.  Access violations carry the faulting range because the BPF
loader turns some of them into account errors.
-/

namespace Svm

/-- How a syscall failed. -/
inductive SyscallErr where
  /-- A memory translation failed (Firedancer sets the `segv_*` fields). -/
  | accessViolation (vaddr len : Nat) (store : Bool)
  /-- A `SyscallError`: bad arguments, too many slices, abort, ... -/
  | syscall
  /-- An instruction error, e.g. compute budget exceeded. -/
  | instr (e : InstrError)
  deriving DecidableEq, Repr

inductive Fault where
  | exceededMaxInstructions
  | executionOverrun
  | callOutsideTextSegment
  | callDepthExceeded
  | unsupportedInstruction
  | invalidInstruction
  | accessViolation (vaddr : U64) (len : Nat) (store : Bool)
  | divideByZero
  | divideOverflow
  | syscallError (e : SyscallErr)
  deriving DecidableEq, Repr

end Svm
