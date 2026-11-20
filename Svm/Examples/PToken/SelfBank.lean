import Svm.Examples.PToken.SelfTransfer
import Svm.Proof.ProgramAccounts

/-! A single compiled owner self-transfer preserves the entire committed
token-program bank view on success and on rollback. -/
namespace Svm.Examples.PToken

/-- Inputs describing the actual aliased instruction and loader-selected
image in an admitted transaction. -/
structure SelfInvocation (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (index : Nat) where
  call : SelfTransfer (t.bpfTopLevel instr index) instr
  image : ReadyProgram
  selected : env.bpfTarget? (t.topLevelContext instr index) instr = some (image, false)
  code : SelfCode.Matches image.program
  flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg
  heap : env.heapSize ≤ heapMax
  signed : call.authority.arg.isSigner = true

abbrev SingleSelfCall (b : SlotBank) (tx : Txn) (a : Admitted) (ix : CompiledInstr) (fee : Nat) :=
  let start := a.instructionContext tx fee
  SelfInvocation (a.executionEnv b.toBank start.accounts) start (tx.instrInfo a.writable ix) 0

/-- All token accounts, mint records and other non-system program accounts
are identical at their bank keys. A successful transaction also has the
precise VM charge and no modeling gap. -/
theorem SingleSelfCall.outcome {b : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome} {ix : CompiledInstr}
    (v : SingleSelfCall b tx a ix o.feePayerLamports) (admitted : admitTxn b.toBank tx = .ok a)
    (actual : executeTxn b.toBank tx = o) (single : tx.instrs = #[ix]) (live : b.Live)
    (fuel : heapCost a.budget.heapSize + SelfPath.units v.call.amount ≤ a.budget.unitLimit)
    (enough : v.call.amount ≤ v.call.balance) :
    (∀ program, program ≠ Pubkey.systemProgram → (b.commitAccounts tx.numSignatures o).programAccounts program = b.programAccounts program) ∧
    (o.error = none → o.unmodelled = none ∧ o.computeUnitsLeft = a.budget.unitLimit-heapCost a.budget.heapSize-SelfPath.units v.call.amount) := by
  cases err : o.error with
  | some e =>
    subst o
    exact ⟨fun program ns => b.failed_txn_preserves_program tx program ns (by simp [err]), by simp⟩
  | none =>
    obtain ⟨a', had, success⟩ := executeTxn_success actual err
    obtain rfl := Except.ok.inj (had.symm.trans admitted)
    have ran := v.call.topLevel _ v.image a'.budget.unitLimit rfl (by decide : 0 < maxInstructionTraceLength)
      v.selected v.flat v.code v.heap fuel v.signed enough
    obtain ⟨accounts, cost, modeled⟩ := a'.execution_single b.toBank tx o.feePayerLamports ix single
    rw [ran] at accounts cost modeled
    have returned := congrArg TxnCtx.accounts accounts
    exact ⟨success.commit_unchanged_program admitted err live (tx.instrInfo a'.writable ix) 0
             (success.after.trans returned),
           fun _ => ⟨success.modeled.trans modeled, success.units.trans cost⟩⟩

end Svm.Examples.PToken
