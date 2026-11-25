import Svm.Proof.ExecutorStart

/-! Keep the VM exit and the loader's writeback together so a program proof
can refer to the memory that this particular instruction handed back. -/
namespace Svm.Executor

theorem writeback_of_exit {invoke : Invoker} {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo}
    {cu : Nat} {image : Elf.Loaded} {deprecated : Bool} {sr : Serialized}
    {last : VmState} {ctx : InvokeCtx}
    (serialized : serializeParameters (serializeCfg env.features) t instr deprecated = .ok sr)
    (paid : heapCost env.heapSize ≤ cu) (heap : env.heapSize ≤ heapMax)
    (ran : run (image.toProgram env.features)
      (syscallHandler env.features (image.toProgram env.features).memCfg invoke)
      (startState env t instr image sr (cu - heapCost env.heapSize))
      (startCtx env t instr sr deprecated) = .exit last ctx)
    (zero : last.getReg 0 = 0) :
    let written := deserializeParameters (serializeCfg env.features)
      (pullAccounts sr.regions instr ctx.txn last.mem) instr deprecated sr.preLens (sr.bufferAfter last.mem.input)
    bpfExecute invoke env t instr cu image deprecated = {txn := written.2, cu := last.cu, result := written.1} := by
  unfold startState startMem startCtx at ran
  unfold serializeCfg at serialized ⊢
  simp [bpfExecute, serialized, Nat.not_lt_of_ge paid, Nat.not_lt_of_ge heap, ran, zero]

end Svm.Executor
