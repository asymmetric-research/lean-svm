import Carlo.Conservation
import Carlo.Executor
import Carlo.InstructionData
import Carlo.OutputSize
import Carlo.FlatWriteback
import Svm.Examples.PTokenAny.Executor

/-! The amount in the submitted instruction, the VM that actually exited,
and the buffer consumed by successful deserialization. -/
namespace Svm.Examples.PToken.Any
open Svm.Examples.Elf.PToken

inductive FundsInstruction where
  | transfer | transferChecked | mintTo | mintToChecked | burn | burnChecked

namespace FundsInstruction

def tag : FundsInstruction → U64
  | .transfer => 3 | .transferChecked => 12
  | .mintTo => 7 | .mintToChecked => 14
  | .burn => 8 | .burnChecked => 15

/-- Authority and exact changes to the participating records. The argument
`amount` comes from the submitted instruction data at the executor boundary. -/
def effect (op : FundsInstruction) (b out : ByteArray) (amount : U64) : Prop :=
  match op with
  | .transfer => Transfer.Authorized b ∧ ExactTransfer b out (Transfer.source b) (Transfer.destination b) amount
  | .transferChecked => TransferChecked.Authorized b ∧
      ExactTransfer b out (TransferChecked.source b) (TransferChecked.destination b) amount
  | .mintTo => MintTo.Authorized b ∧ ExactMint b out (MintTo.mint b) (MintTo.destination b) amount
  | .mintToChecked => MintToChecked.Authorized b ∧
      ExactMint b out (MintToChecked.mint b) (MintToChecked.destination b) amount
  | .burn => Burn.Authorized b ∧ ExactBurn b out (Burn.source b) (Burn.mint b) amount
  | .burnChecked => BurnChecked.Authorized b ∧
      ExactBurn b out (BurnChecked.source b) (BurnChecked.mint b) amount

private theorem onSuccess_and {p : Program} {valid : ByteArray → Prop} {q r : ByteArray → ByteArray → Prop}
    (left : OnSuccess p valid q) (right : OnSuccess p valid r) :
    OnSuccess p valid fun b out => q b out ∧ r b out :=
  fun E m n last env entry call ran ok =>
    ⟨left E m n last env entry call ran ok, right E m n last env entry call ran ok⟩

private theorem vm_effect (op : FundsInstruction) :
    OnSuccess prog (fun b => Abi.WellFormed b ∧ tagOf b = op.tag) (fun b out =>
      op.effect b out (fieldAt b (Abi.instrOffset b + 1) 8) ∧ out.size = b.size) := by
  cases op with
  | transfer => exact onSuccess_and Transfer.exactAmounts Transfer.output_size
  | transferChecked => exact onSuccess_and TransferChecked.exactAmounts TransferChecked.output_size
  | mintTo => exact onSuccess_and MintTo.exactAmounts MintTo.output_size
  | mintToChecked => exact onSuccess_and MintToChecked.exactAmounts MintToChecked.output_size
  | burn => exact onSuccess_and Burn.exactAmounts Burn.output_size
  | burnChecked => exact onSuccess_and BurnChecked.exactAmounts BurnChecked.output_size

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
  obtain ⟨effect, size⟩ := op.vm_effect _ start steps last.toMachine envFor entry ⟨well, tagRead⟩ trace zero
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

end FundsInstruction
end Svm.Examples.PToken.Any
