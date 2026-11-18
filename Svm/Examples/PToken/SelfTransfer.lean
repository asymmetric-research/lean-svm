import Svm.Examples.PToken.SelfExit
import Svm.Proof.Invocation

/-! Execute the duplicate-account path on the loader's actual serialization. -/
namespace Svm.Examples.PToken.SelfTransfer
open SelfPath

variable {t : TxnCtx} {instr : InstrInfo}

private def pathInput (call : SelfTransfer t instr) {sr : Serialized}
    (layout : AlignedInput.CallLayout sr instr call.source call.destination call.authority)
    (p : Program) (mem : Memory) (input : mem.input = sr.inputRegions t instr) (room : 4096 ≤ mem.stack.size)
    (signed : call.authority.arg.isSigner = true) : Input p := {
  initial := mem, length := call.length, amount := call.amount, balance := call.balance, owner := call.authority.key
  stackRoom := room
  reads := fun after same => call.reads layout p after (same.trans (input.trans (FlatInput.inputRegions layout.regions t instr))) signed }

private theorem entry {p : Program} (x : Input p) (code : SelfCode.Matches p) (cu : Nat) (r2 : U64) :
    x.At 225 (p.initState cu x.initial r2).toMachine ∧ (p.initState cu x.initial r2).getReg 1 = base :=
  ⟨⟨code.2.1, by rw [Program.initState_framePointer, code.1]; rfl, rfl, Memory.StackOnly.refl x.initial⟩,
    by simp [Program.initState, Machine.getReg, base]⟩

/-- The pointer comparison in the loaded transfer handler takes the self-transfer
branch. The stack is the only memory segment changed in reaching it. -/
theorem reaches_alias (call : SelfTransfer t instr)
    {p : Program} (code : SelfCode.Matches p) (cu : Nat) (r2 : U64) (signed : call.authority.arg.isSigner = true) :
    ∃ sr, serializeParameters AlignedInput.flatCfg t instr false = .ok sr ∧
      ∀ (mem : Memory), mem.input = sr.inputRegions t instr → 4096 ≤ mem.stack.size →
        RunsTo p 66 (p.initState cu mem r2).toMachine (fun s =>
          s.pc = 5774 ∧ s.getReg 3 = sourcePtr ∧ s.getReg 5 = sourcePtr ∧ s.getReg 8 = call.amount ∧
          s.mem.StackWord 2040 authorityPtr ∧ Memory.StackOnly mem s.mem) := by
  obtain ⟨sr, ok, layout⟩ := AlignedInput.serialize_call instr call.source call.destination call.authority
    call.accounts call.keyLimit call.program
  refine ⟨sr, ok, ?_⟩
  intro mem input room
  let x := call.pathInput layout p mem input room signed
  obtain ⟨atEntry, baseReg⟩ := entry x code cu r2
  obtain ⟨last, steps, h⟩ := (resolve code atEntry baseReg).bind fun _ ptrs => parse code ptrs
  exact ⟨last, steps, h.pcEq, h.destination, h.source, h.amount, h.authority, h.scratch⟩

/-- A funded signed self-transfer returns the original transaction context,
including every account and its metadata, after actual loader writeback. -/
theorem execute (call : SelfTransfer t instr) (invoke : Invoker) (env : ExecEnv) (rp : ReadyProgram) (cu : Nat)
    (flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg) (code : SelfCode.Matches rp.program)
    (heap : env.heapSize ≤ heapMax) (fuel : heapCost env.heapSize + units call.amount ≤ cu)
    (signed : call.authority.arg.isSigner = true) (enough : call.amount ≤ call.balance) :
    bpfExecute invoke env t instr cu rp false = {txn := t, cu := cu-heapCost env.heapSize-units call.amount, result := .ok ()} := by
  obtain ⟨sr, serialized, layout⟩ := AlignedInput.serialize_call instr call.source call.destination call.authority
    call.accounts call.keyLimit call.program
  apply bpfExecute_of_exits_with_memory invoke env t instr rp false cu (units call.amount) (flat ▸ serialized) heap fuel
    (fun result => result = {txn := t, cu := cu-heapCost env.heapSize-units call.amount, result := .ok ()})
  intro mem r2 input delta stack _
  let x := call.pathInput layout rp.program mem input (stack ▸ (by decide : 4096 ≤ stackMax)) signed
  obtain ⟨atEntry, baseReg⟩ := entry x code (cu-heapCost env.heapSize) r2
  have single : x.length ≠ 355 := fun eq =>
    call.singleOwner (call.authorityFits.dataSize_word.symm.trans (congrArg UInt64.toNat eq))
  obtain ⟨last, exits, status, scratch⟩ := SelfPath.exit code atEntry baseReg enough single
  have sourceFits : AlignedOutput.AccountFits call.source.account :=
    ⟨call.sourceLamports, by rw [call.sourceSize]; decide⟩
  have destFits := (call.source.same_slot call.destination call.same).2 ▸ sourceFits
  have original := AlignedOutput.writeback_original layout.regions AlignedInput.flatCfg instr t last.mem false
    (scratch.input.trans input) (scratch.resizeDelta.trans delta)
  refine ⟨last, exits, ?_⟩
  rw [flat]
  exact bpfReturn_ok _ status (original.trans (AlignedOutput.roundtrip_of_layout instr call.source call.destination
    call.authority call.accounts layout.toThreeLayout sourceFits destFits call.authorityFits))

/-- The dispatcher charges the self-transfer and returns with exactly its
post-mark account table. The trace and runtime sysvar update are retained. -/
theorem topLevel {index : Nat} (call : SelfTransfer (t.bpfTopLevel instr index) instr)
    (env : ExecEnv) (rp : ReadyProgram) (cu : Nat) (empty : t.stack = []) (room : t.trace.size < maxInstructionTraceLength)
    (target : env.bpfTarget? (t.topLevelContext instr index) instr = some (rp, false))
    (flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg) (code : SelfCode.Matches rp.program)
    (heap : env.heapSize ≤ heapMax) (fuel : heapCost env.heapSize + units call.amount ≤ cu)
    (signed : call.authority.arg.isSigner = true) (enough : call.amount ≤ call.balance) :
    executeTopLevel env t instr cu index = {
      txn := {t.bpfTopLevel instr index with stack := []}
      cu := cu-heapCost env.heapSize-units call.amount, result := .ok ()} := by
  have body := call.execute (executeInstrN (maxInstructionStackDepth-1) env) env rp cu flat code heap fuel signed enough
  have program : t.programKey? instr = some Pubkey.tokenProgram := by
    simpa only [TxnCtx.programKey?, TxnCtx.bpfTopLevel_keys] using call.program
  exact executeTopLevel_bpf_ok empty program room target _ body rfl rfl (fun _ => rfl)

end Svm.Examples.PToken.SelfTransfer
