import Refinement.Image
import Refinement.BankFields
import Refinement.Trace
import ProofFunds.NativeFlag
import Svm.Proof.BankRecord

set_option autoImplicit false

/-! The six instruction theorems applied to the actual exit, copy-back and
commit of the current SVM. Amount and opcode come from the submitted bytes. -/
namespace Svm.Examples.PToken.Pinned
open Svm.VMRefinement
open ProofVM.Examples.PToken.Any (FundsInstruction)

/-- The input bounds used by the binary proofs. All concern pre-execution
data. Signers, aliases, balances and the wire amount are otherwise arbitrary. -/
structure Call (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (op : FundsInstruction) : Prop where
  flat : env.features.active .virtual_address_space_adjustments = false
  heap : env.heapSize = ProofVM.defaultHeapSize
  accounts : ∀ i a, t.instrAccount? instr i = some a → a.data.size ≤ maxPermittedDataLength
  length : instr.data.size ≤ 2^30
  amount : 9 ≤ instr.data.size
  opcode : ProofVM.fieldAt instr.data 0 1 = op.tag

private theorem input_mem (m : Machine) : (machine m).input = m.mem.bytes (.input 0) :=
  bytes m.mem (.input 0)

private theorem entry {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {sr : Serialized} {cu : Nat}
    (flat : sr.regions = #[FlatInput.descriptor sr.buffer.size]) (heap : env.heapSize = ProofVM.defaultHeapSize) :
    let m := machine (BpfRun.start env t instr ready sr cu).toMachine
    ProofVM.Entry m ∧ m.input = sr.buffer := by
  intro m
  have inputRegion : m.mem.input = #[VMRefinement.input (FlatInput.region sr.buffer)] := by
    change (sr.inputRegions t instr).map VMRefinement.input = _
    rw [FlatInput.inputRegions flat]; simp [FlatInput.regions]
  refine ⟨⟨rfl, ?_, ?_, ⟨_, inputRegion, rfl, rfl⟩, ?_, ?_⟩, ProofVM.Memory.SingleInput.inputBuf_eq inputRegion⟩
  · rw [show m.getReg 1 = ((BpfRun.start env t instr ready sr cu).getReg 1).toBitVec from reg _ _]; rfl
  · rw [show m.getReg 10 = ((BpfRun.start env t instr ready sr cu).getReg 10).toBitVec from reg _ _]; rfl
  · exact (ProofVM.zeroBytes_eq _).symm
  · change ByteArray.mk (Array.replicate env.heapSize 0) = _
    rw [heap]; exact (ProofVM.zeroBytes_eq _).symm

/-- Any binary proof in the syscall-aware semantics can be applied to the actual
exit of main's metered executor for this image. -/
theorem returned_onSuccess {invoke : Invoker} {env : ExecEnv} {t : TxnCtx}
    {instr : InstrInfo} {cu : Nat} {sr : Serialized} {last : VmState} {ctx : InvokeCtx}
    (flat : sr.regions = #[FlatInput.descriptor sr.buffer.size]) (heap : env.heapSize = ProofVM.defaultHeapSize)
    (ret : BpfRun.Returned invoke env t instr cu ready false sr last ctx)
    {P : ByteArray → Prop} {Q : ByteArray → ByteArray → Prop}
    (proof : ProofVM.OnSuccess Legacy.prog P Q) (pre : P sr.buffer) :
    Q sr.buffer (last.mem.bytes (.input 0)) := by
  let initial := BpfRun.start env t instr ready sr cu
  have ⟨n, steps⟩ := VMRefinement.run_exit (p := ready.program) rfl covered ret.ran
  rw [program_eq] at steps
  obtain ⟨start, input⟩ := entry (cu := cu) (t := t) (instr := instr) flat heap
  have cfg : (VMRefinement.env (envOf ready.program.memCfg (BpfRun.context env t instr sr false))).For Legacy.prog := by
    change config ready.program.memCfg = Legacy.prog.memCfg
    rw [← program_eq, memCfg]
  have zero : (machine last.toMachine).getReg 0 = 0 := (reg _ _).trans (congrArg UInt64.toBitVec ret.zero)
  have result := proof _ (machine initial.toMachine) n (machine last.toMachine) cfg start (input ▸ pre) steps zero
  rwa [input, input_mem] at result

/-- The same physical offsets identify all effects, including self-transfers,
changes to a delegate allowance, and the full output of the binary. -/
structure Effects (op : FundsInstruction) (input out : ByteArray) (amount : ProofVM.U64) : Prop where
  amounts : op.effect input out amount
  output : out = op.output input
  frame : op.Frame input out
  endpoints : op.HasEndpoints input
  lamports : op.dataOnly input → ∀ j, j < ProofVM.Abi.numAccounts input →
    ProofVM.Abi.lamports out (ProofVM.Abi.account input j) = ProofVM.Abi.lamports input (ProofVM.Abi.account input j)

theorem returned_effect {op : FundsInstruction} {invoke : Invoker} {env : ExecEnv} {t : TxnCtx}
    {instr : InstrInfo} {cu : Nat} {sr : Serialized} {last : VmState} {ctx : InvokeCtx}
    (call : Call env t instr op) (ret : BpfRun.Returned invoke env t instr cu ready false sr last ctx) :
    Effects op sr.buffer (sr.bufferAfter last.mem.input) (ProofVM.fieldAt instr.data 1 8) := by
  have layout := serialized call.flat ret.serialized call.accounts call.length
  have pre : ProofVM.Abi.WellFormed sr.buffer ∧ ProofVM.Examples.PToken.Any.tagOf sr.buffer = op.tag :=
    ⟨layout.well, (layout.field 0 1 (by have := call.amount; omega)).trans call.opcode⟩
  obtain ⟨effect, size⟩ := returned_onSuccess layout.flat call.heap ret (op.onSuccess) pre
  rw [layout.field 1 8 (by have := call.amount; omega)] at effect
  rw [FlatInput.bufferAfter_of_size (mem := last.mem) layout.flat size]
  exact ⟨effect, returned_onSuccess layout.flat call.heap ret op.output_exact pre,
    returned_onSuccess layout.flat call.heap ret op.framed pre,
    returned_onSuccess layout.flat call.heap ret op.hasEndpoints pre,
    returned_onSuccess layout.flat call.heap ret op.data_lamports pre⟩

theorem executed {op : FundsInstruction} {invoke : Invoker} {env : ExecEnv} {t : TxnCtx}
    {instr : InstrInfo} {cu : Nat} (call : Call env t instr op)
    (ok : (bpfExecute invoke env t instr cu ready false).result = .ok ()) :
    ∃ sr last ctx, BpfRun.Returned invoke env t instr cu ready false sr last ctx ∧
      SerializedInput t sr instr ∧
      Effects op sr.buffer (sr.bufferAfter last.mem.input) (ProofVM.fieldAt instr.data 1 8) ∧
      AlignedOutput.Readback (pullAccounts sr.regions instr ctx.txn last.mem)
        (bpfExecute invoke env t instr cu ready false).txn (sr.bufferAfter last.mem.input)
        (AlignedInput.recordOffsets instr sr.preLens) := by
  obtain ⟨sr, last, ctx, ret, read⟩ := BpfRun.slots_of_ok call.flat ok
  have effect := returned_effect call ret
  exact ⟨sr, last, ctx, ret, serialized call.flat ret.serialized call.accounts call.length, effect, read⟩

/-- An admitted transaction fits the lock limit. The deserializer's physical
lookups prove that even a duplicate argument refers to a real opening slot. -/
private theorem bounded_at_commit {b : SlotBank} {tx : Txn} {a : Admitted} {ix : CompiledInstr}
    (admitted : admitTxn b.toBank tx = .ok a) (fee : Nat) {base final : TxnCtx} {out : ByteArray} {pre : Array Nat} :
    let t := a.instructionContext tx fee
    let instr := tx.instrInfo a.writable ix
    base.accounts = (t.bpfTopLevel instr 0).accounts →
    AlignedOutput.Readback base final out (AlignedInput.recordOffsets instr pre) → BoundedSlots instr := by
  intro t instr baseAt read i hi
  let k := slotAt instr i
  obtain ⟨ptr, hp⟩ := AlignedInput.recordOffsets_has_arg instr pre hi
  have entry := read.slot k
  change AlignedInput.recordOffsets instr pre k = some ptr at hp
  rw [hp] at entry
  obtain ⟨original, _, atSlot, _, _⟩ := entry
  rw [baseAt] at atSlot
  have mark := t.bpfTopLevel_lamports instr 0 k
  have facts := admitTxn_facts admitted
  have size : t.accounts.size = a.keys.size := by simp [t, Admitted.instructionContext, facts.before]
  have valid : k < t.accounts.size := by
    apply Classical.byContradiction
    intro outside
    rw [atSlot, getElem?_neg t.accounts k outside] at mark
    contradiction
  exact Nat.lt_of_lt_of_le valid (size.symm ▸ Nat.le_trans facts.size (by decide : maxTxnAccounts ≤ 256))

theorem committed {op : FundsInstruction} {b : SlotBank} {tx : Txn} {o : TxnOutcome} {a : Admitted}
    {ix : CompiledInstr} {key : Pubkey}
    (ran : executeTxn b.toBank tx = o) (ok : o.error = none) (modeled : o.unmodelled = none)
    (admitted : admitTxn b.toBank tx = .ok a) (single : tx.instrs = #[ix]) :
    let t := a.instructionContext tx o.feePayerLamports
    let env := a.executionEnv b.toBank t.accounts
    let instr := tx.instrInfo a.writable ix
    t.programKey? instr = some key →
    env.bpfTarget? (t.topLevelContext instr 0) instr = some (ready, false) →
    Call env (t.bpfTopLevel instr 0) instr op →
    ∃ sr last ctx, BpfRun.Returned (executeInstrN (maxInstructionStackDepth-1) env) env (t.bpfTopLevel instr 0)
      instr a.budget.unitLimit ready false sr last ctx ∧
      SerializedInput (t.bpfTopLevel instr 0) sr instr ∧
      Effects op sr.buffer (sr.bufferAfter last.mem.input) (ProofVM.fieldAt instr.data 1 8) ∧
      BankReadback b (b.commitAccounts tx.numSignatures o) a (t.bpfTopLevel instr 0)
        (sr.bufferAfter last.mem.input) (AlignedInput.recordOffsets instr sr.preLens)
      ∧ BoundedSlots instr ∧ ∀ i, i < instr.accounts.size →
          BankArgument b (b.commitAccounts tx.numSignatures o) a tx ix (t.bpfTopLevel instr 0) sr.buffer (op.output sr.buffer) i := by
  intro t env instr prog selected call
  obtain ⟨sr, last, ctx, ret, bank⟩ :=
    BpfRun.committed_slots ran ok modeled admitted single call.flat prog selected
  have effect := returned_effect call ret
  have layout := serialized call.flat ret.serialized call.accounts call.length
  have host : ctx.txn.accounts = (t.bpfTopLevel instr 0).accounts :=
    ready.program.run_exit_accounts syscall_table ret.ran
  have baseAt := (congrArg TxnCtx.accounts (AlignedOutput.pull_flat layout.flat instr ctx.txn last.mem)).trans host
  have original := bank.of_accounts baseAt
  have bounded := bounded_at_commit admitted o.feePayerLamports baseAt (AlignedOutput.deserialize_slots call.flat ret.written)
  refine ⟨sr, last, ctx, ret, layout, effect, original, bounded, ?_⟩
  intro i hi
  rw [← effect.output]
  exact bankArgument (t.bpfTopLevel_keys instr 0) layout original bounded hi

end Svm.Examples.PToken.Pinned
