import Svm.Proof.Exits
import Svm.Spec.Runtime.Executor

/-! Lift a syscall-free proof from VM initialization to the runtime instruction
outcome. The VM proof can quantify over the initial stack, heap and r2. -/
namespace Svm

/-- Apply a verified VM path and return postcondition to the real loader,
including heap setup, compute charging, status interpretation and writeback. -/
theorem bpfExecute_of_exits_with_memory (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo)
    (rp : ReadyProgram) (deprecated : Bool) (cu n : Nat) {sr : Serialized}
    (serialized : serializeParameters (.ofFeatures env.features) t instr deprecated = .ok sr)
    (heap : env.heapSize ≤ heapMax) (fuel : heapCost env.heapSize + n ≤ cu) (post : InstrOutcome → Prop)
    (path : ∀ (mem : Memory) (r2 : U64), mem.input = sr.inputRegions t instr → mem.resizeDelta = t.resizeDelta →
      mem.stack.size = stackMax → mem.rodata = rp.loaded.image.extract 0 rp.loaded.rodataSz →
      ∃ last, ExitsIn rp.program n (rp.program.initState (cu-heapCost env.heapSize) mem r2).toMachine last ∧
        post (bpfReturn (.ofFeatures env.features) sr t instr deprecated {last with cu := cu-heapCost env.heapSize-n})) :
    post (bpfExecute invoke env t instr cu rp deprecated) := by
  let mem : Memory := { rodata := rp.loaded.image.extract 0 rp.loaded.rodataSz
                        stack := ByteArray.mk (Array.replicate stackMax 0)
                        heap := ByteArray.mk (Array.replicate env.heapSize 0)
                        input := sr.inputRegions t instr, resizeDelta := t.resizeDelta }
  let r2 := UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)
  let ctx : InvokeCtx := { features := env.features, txn := t, instr, isDeprecated := deprecated,
                           sysvars := env.sysvars, epochStakes := env.epochStakes, accMetas := sr.metas, regions := sr.regions }
  obtain ⟨last, exits, result⟩ := path mem r2 rfl rfl (by exact Array.size_replicate) rfl
  have ran := exits.run (syscallHandler env.features rp.program.memCfg invoke) ctx
    (cu-heapCost env.heapSize) (by omega)
  change run rp.program _ (rp.program.initState _ mem r2) ctx = _ at ran
  dsimp only [mem, r2, ctx] at ran
  simpa only [bpfExecute, serialized, show ¬ heapCost env.heapSize > cu by omega,
    Nat.not_lt_of_ge heap, ite_false, ran, Id.run, pure, bind] using result

/-- Lift a path that needs only the serialized input and allocation counter. -/
theorem bpfExecute_of_exits (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo)
    (rp : ReadyProgram) (deprecated : Bool) (cu n : Nat) {sr : Serialized}
    (serialized : serializeParameters (.ofFeatures env.features) t instr deprecated = .ok sr)
    (heap : env.heapSize ≤ heapMax) (fuel : heapCost env.heapSize + n ≤ cu) (post : InstrOutcome → Prop)
    (path : ∀ (mem : Memory) (r2 : U64), mem.input = sr.inputRegions t instr → mem.resizeDelta = t.resizeDelta →
      ∃ last, ExitsIn rp.program n (rp.program.initState (cu-heapCost env.heapSize) mem r2).toMachine last ∧
        post (bpfReturn (.ofFeatures env.features) sr t instr deprecated {last with cu := cu-heapCost env.heapSize-n})) :
    post (bpfExecute invoke env t instr cu rp deprecated) :=
  bpfExecute_of_exits_with_memory invoke env t instr rp deprecated cu n serialized heap fuel post
    (fun mem r2 input delta _ _ => path mem r2 input delta)

/-- A zero VM status passes through the loader's actual deserialization result. -/
theorem bpfReturn_ok {cfg : SerializeCfg} {sr : Serialized} {t final : TxnCtx} {instr : InstrInfo}
    {deprecated : Bool} {m : Machine} (cu : Nat) (zero : m.getReg 0 = 0)
    (wrote : deserializeParameters cfg (pullAccounts sr.regions instr t m.mem) instr deprecated
      sr.preLens (sr.bufferAfter m.mem.input) = (.ok (), final)) :
    bpfReturn cfg sr t instr deprecated {m with cu} = {txn := final, cu, result := .ok ()} := by
  simp [bpfReturn, zero, wrote, Completion.ofExcept]

end Svm
