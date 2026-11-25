import Svm.Proof.AlignedSlots
import Svm.Proof.Invocation
import Svm.Proof.Exec.RegionRun

/-! Recover the actual VM exit and map its output to physical transaction
accounts. This direction of the executor theorem starts with a successful
call, so it does not require a caller to supply the program's trace. -/

namespace Svm.BpfRun

def start (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (rp : ReadyProgram) (sr : Serialized)
    (cu : Nat) : VmState :=
  let mem : Memory :=
    { rodata := rp.loaded.image.extract 0 rp.loaded.rodataSz
      stack := ByteArray.mk (Array.replicate stackMax 0)
      heap := ByteArray.mk (Array.replicate env.heapSize 0)
      input := sr.inputRegions t instr, resizeDelta := t.resizeDelta }
  let r2 := if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0
  rp.program.initState (cu - heapCost env.heapSize) mem (UInt64.ofNat r2)

def context (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (sr : Serialized) (deprecated : Bool) : InvokeCtx :=
  { features := env.features, txn := t, instr, isDeprecated := deprecated, sysvars := env.sysvars,
    epochStakes := env.epochStakes, accMetas := sr.metas, regions := sr.regions }

/-- Entry, exit, and writeback all refer to the same serialization and run. -/
structure Returned (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat)
    (rp : ReadyProgram) (deprecated : Bool) (sr : Serialized) (last : VmState) (ctx : InvokeCtx) : Prop where
  serialized : serializeParameters (.ofFeatures env.features) t instr deprecated = .ok sr
  ran : run rp.program (syscallHandler env.features rp.program.memCfg invoke)
    (start env t instr rp sr cu) (context env t instr sr deprecated) = .exit last ctx
  zero : last.getReg 0 = 0
  written : deserializeParameters (.ofFeatures env.features) (pullAccounts sr.regions instr ctx.txn last.mem)
    instr deprecated sr.preLens (sr.bufferAfter last.mem.input) =
      (.ok (), (bpfExecute invoke env t instr cu rp deprecated).txn)

/-- In either ABI and every mapping mode, the exit used for writeback has
no writable account-data mapping without authority in its current context. -/
theorem Returned.regionsValid {invoke env t instr cu rp deprecated sr last ctx}
    (ret : Returned invoke env t instr cu rp deprecated sr last ctx) : LiveRegions ctx last.mem := by
  let s := start env t instr rp sr cu
  have h := runFuel_regionsValid rp.program env.features rp.program.memCfg invoke (s.cu + 1) s
    (context env t instr sr deprecated) (serialize_regionsValid ret.serialized)
  change (run _ _ _ _).RegionsValid at h
  rw [ret.ran] at h
  exact h

theorem returned_of_ok {invoke : Invoker} {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {cu : Nat}
    {rp : ReadyProgram} {deprecated : Bool} (ok : (bpfExecute invoke env t instr cu rp deprecated).result = .ok ()) :
    ∃ sr last ctx, Returned invoke env t instr cu rp deprecated sr last ctx := by
  cases serialized : serializeParameters (.ofFeatures env.features) t instr deprecated with
  | error e => simp [bpfExecute, serialized] at ok
  | ok sr =>
    by_cases fee : heapCost env.heapSize > cu
    · simp [bpfExecute, serialized, fee] at ok
    by_cases heap : env.heapSize > heapMax
    · simp [bpfExecute, serialized, fee, heap] at ok
    cases ran : run rp.program (syscallHandler env.features rp.program.memCfg invoke)
        (start env t instr rp sr cu) (context env t instr sr deprecated) with
    | gap _ last ctx =>
      unfold start context at ran
      simp [bpfExecute, serialized, fee, heap, ran] at ok
    | fault f last ctx =>
      unfold start context at ran
      simp only [bpfExecute, serialized, fee, heap, ite_false, ran, Id.run, pure, bind] at ok
      repeat' (first | cases ok | split at ok)
    | exit last ctx =>
      have trace := ran
      unfold start context at trace
      have eq : bpfExecute invoke env t instr cu rp deprecated =
          bpfReturn (.ofFeatures env.features) sr ctx.txn instr deprecated last := by
        simp only [bpfExecute, serialized, fee, heap, ite_false, trace, Id.run, pure, bind]
      rw [eq] at ok
      by_cases status : (last.getReg 0).toNat = 0
      · have zero : last.getReg 0 = 0 := UInt64.toNat_inj.mp status
        refine ⟨sr, last, ctx, serialized, ran, zero, ?_⟩
        rw [eq]
        simp only [bpfReturn, status, ne_eq, eq_self, not_true_eq_false, ite_false, Id.run, pure] at ok ⊢
        exact Prod.ext (Completion.ofExcept_ok.mp ok) rfl
      · simp [bpfReturn, status] at ok

/-- A successful main-executor call using the flat aligned ABI returns exactly
the accounts described by the VM's writeback buffer at their physical slots. -/
theorem slots_of_ok {invoke : Invoker} {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {cu : Nat}
    {rp : ReadyProgram} (flat : env.features.active .virtual_address_space_adjustments = false)
    (ok : (bpfExecute invoke env t instr cu rp false).result = .ok ()) :
    ∃ sr last ctx, Returned invoke env t instr cu rp false sr last ctx ∧
      AlignedOutput.Readback (pullAccounts sr.regions instr ctx.txn last.mem)
        (bpfExecute invoke env t instr cu rp false).txn
        (sr.bufferAfter last.mem.input) (AlignedInput.recordOffsets instr sr.preLens) := by
  obtain ⟨sr, last, ctx, ret⟩ := returned_of_ok ok
  exact ⟨sr, last, ctx, ret, AlignedOutput.deserialize_slots flat ret.written⟩

end Svm.BpfRun
