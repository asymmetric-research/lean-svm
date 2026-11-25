import ProofFunds.AlignedSlots
import ProofFunds.InstructionEffect
import ProofFunds.Executor
import ProofFunds.InstructionData
import ProofFunds.FlatWriteback
import Svm.Examples.PTokenAny.Executor

/-! The amount in the submitted instruction, the VM that actually exited,
and the buffer consumed by successful deserialization. -/
namespace Svm.Examples.PToken.Any
open Svm.Examples.Elf.PToken

namespace FundsInstruction

/-- For any successful executor call with this wire opcode and eight amount
bytes, the authorized natural-number effect holds in the actual writeback
buffer. Deserializing that very buffer yields the executor's transaction
context. Record-to-bank-address correspondence is a separate theorem. -/
theorem executed (op : FundsInstruction) {invoke : Invoker} {env : ExecEnv} {t : TxnCtx}
    {instr : InstrInfo} {cu : Nat} (runtime : Runs env t instr)
    (hasAmount : 9 ≤ instr.data.size) (opcode : fieldAt instr.data 0 1 = op.tag)
    (ok : (bpfExecute invoke env t instr cu loaded false).result = .ok ()) :
    ∃ (sr : Serialized) (last : VmState) (ctx : InvokeCtx),
      serializeParameters (Executor.serializeCfg env.features) t instr false = .ok sr ∧
      run (loaded.toProgram env.features)
        (syscallHandler env.features (loaded.toProgram env.features).memCfg invoke)
        (Executor.startState env t instr loaded sr (cu - heapCost env.heapSize))
        (Executor.startCtx env t instr sr false) = .exit last ctx ∧
      let out := sr.bufferAfter last.mem.input
      op.effect sr.buffer out (fieldAt instr.data 1 8) ∧
      deserializeParameters (Executor.serializeCfg env.features)
        (pullAccounts sr.regions instr ctx.txn last.mem) instr false sr.preLens out =
        (.ok (), (bpfExecute invoke env t instr cu loaded false).txn) := by
  obtain ⟨sr, last, ctx, serialized, ran, zero⟩ := Executor.bpfExecute_ok ok
  obtain ⟨start, steps, entry, well, input, _, _, envFor, trace⟩ :=
    Executor.run_startState runtime.oneBuffer loaded_version runtime.heap serialized runtime.data runtime.instrData ran
  rw [runtime.program] at envFor trace
  have wire := Serialize.instructionFields (.inl runtime.oneBuffer) serialized runtime.data runtime.instrData
  have tagRead : tagOf start.input = op.tag := by
    rw [input]
    exact (wire.read 0 1 (by omega)).trans opcode
  obtain ⟨effect, size⟩ := op.onSuccess _ start steps last.toMachine envFor entry ⟨well, tagRead⟩ trace zero
  rw [input, wire.read 1 8 (by omega)] at effect
  rw [input] at size
  have flat := Serialize.run_regions runtime.oneBuffer serialized
  have copied := FlatInput.bufferAfter_of_size (mem := last.mem) flat size
  have paid : heapCost env.heapSize ≤ cu := by rw [runtime.heap]; exact Nat.zero_le _
  have heap : env.heapSize ≤ heapMax := by rw [runtime.heap]; decide
  have result := Executor.writeback_of_exit serialized paid heap ran zero
  refine ⟨sr, last, ctx, serialized, ran, ?_, ?_⟩
  · rw [copied]
    exact effect
  · exact Prod.ext (by simpa only [result] using ok) (by rw [result])

/-- The loader's actual transaction slots are projections of the very buffer
on which the six VM effects hold. The offset map resolves aliases by physical
transaction index and also specifies every slot outside the instruction. -/
theorem executed_slots (op : FundsInstruction) {invoke : Invoker} {env : ExecEnv} {t : TxnCtx}
    {instr : InstrInfo} {cu : Nat} (runtime : Runs env t instr)
    (hasAmount : 9 ≤ instr.data.size) (opcode : fieldAt instr.data 0 1 = op.tag)
    (ok : (bpfExecute invoke env t instr cu loaded false).result = .ok ()) :
    ∃ (sr : Serialized) (last : VmState) (ctx : InvokeCtx),
      serializeParameters (Executor.serializeCfg env.features) t instr false = .ok sr ∧
      run (loaded.toProgram env.features)
        (syscallHandler env.features (loaded.toProgram env.features).memCfg invoke)
        (Executor.startState env t instr loaded sr (cu - heapCost env.heapSize))
        (Executor.startCtx env t instr sr false) = .exit last ctx ∧
      let out := sr.bufferAfter last.mem.input
      op.effect sr.buffer out (fieldAt instr.data 1 8) ∧
      AlignedOutput.Readback (pullAccounts sr.regions instr ctx.txn last.mem)
        (bpfExecute invoke env t instr cu loaded false).txn out (AlignedInput.recordOffsets instr sr.preLens) := by
  obtain ⟨sr, last, ctx, serialized, ran, effect, wrote⟩ := op.executed runtime hasAmount opcode ok
  exact ⟨sr, last, ctx, serialized, ran, effect, AlignedOutput.deserialize_slots runtime.oneBuffer wrote⟩

end FundsInstruction
end Svm.Examples.PToken.Any
