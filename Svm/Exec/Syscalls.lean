import Svm.Exec.Specialize
import Svm.Exec.CompileForExec
import Svm.Exec.Syscall
import Svm.Exec.Ed25519
import Svm.Spec.Runtime.Executor

namespace Svm.Exec.Syscalls

compile_for_exec Sys.writeSlice as writeSlice
compile_for_exec Sys.u64At as u64At
compile_for_exec Sys.readSliceDescs as readSliceDescs
compile_for_exec Sys.readDescBytes as readDescBytes
compile_for_exec Sys.memmoveCore as memmoveCore
compile_for_exec Sys.memcpy as memcpy
compile_for_exec Sys.memmove as memmove
compile_for_exec Sys.memset as memset
compile_for_exec Sys.memcmp as memcmp
compile_for_exec Sys.getClock as getClock
compile_for_exec Sys.getEpochSchedule as getEpochSchedule
compile_for_exec Sys.getRent as getRent
compile_for_exec Sys.getLastRestartSlot as getLastRestartSlot
compile_for_exec Sys.getEpochRewards as getEpochRewards
compile_for_exec Sys.getSysvar as getSysvar
compile_for_exec Sys.getReturnData as getReturnData
compile_for_exec Sys.getProcessedSiblingInstruction as sibling
compile_for_exec Svm.derivePda as derivePda
compile_for_exec Sys.createProgramAddress as createProgramAddress
compile_for_exec Sys.tryFindProgramAddress as tryFindProgramAddress
compile_for_exec Sys.translateSigners as translateSigners
compile_for_exec Sys.invokeSignedCore as invokeSignedCore
compile_for_exec Sys.invokeSigned as invokeSigned
compile_for_exec Sys.table as table
compile_for_exec Sys.byName? as byName
private def call (f : FeatureSet) (cfg : MemCfg) (invoke : Invoker) (key : U32) (s : VmState) (ctx : InvokeCtx) :
    Refinement (syscallHandler f cfg invoke key s ctx) := ⟨_, by unfold syscallHandler; rfl⟩

def handler (f : FeatureSet) (cfg : MemCfg) (invoke : Invoker) : SyscallHandler InvokeCtx :=
  fun key s ctx => (call f cfg invoke key s ctx).val

@[csimp] theorem handler_eq : Svm.syscallHandler = handler := by
  funext f cfg invoke key s ctx
  exact (call f cfg invoke key s ctx).property.symm

end Svm.Exec.Syscalls
