import Svm.Proof.Invocation
import Svm.Examples.PToken.OwnerLedger
import Svm.Examples.PToken.ZeroTransfer

/-! Ordinary transfers at the runtime's top-level instruction boundary. -/
namespace Svm.Examples.PToken
open FlatTransfer

/-- Starting an instruction preserves holdings even when the instructions
sysvar is loaded and the runtime stores its new index. -/
theorem Ledger.total_bpfTopLevel (t : TxnCtx) (instr : InstrInfo) (index : Nat) (program mint : Pubkey) :
    Ledger.total program mint (t.bpfTopLevel instr index).accounts = Ledger.total program mint t.accounts :=
  congrArg Array.sum (t.bpfTopLevel_map instr index (Ledger.holding program mint)
    (fun a _ => Ledger.holding_mark program mint a index))

namespace OwnerTransfer
variable {t : TxnCtx} {instr : InstrInfo} {index : Nat}

private theorem before_program (call : OwnerTransfer (t.bpfTopLevel instr index) instr) :
    t.programKey? instr = some call.program := by
  simpa only [TxnCtx.programKey?, TxnCtx.bpfTopLevel_keys] using call.programKey

/-- A successful, positive transfer as executed by the real dispatcher. The
receipt refers to the accounts after the sysvar mark. Every mint's total is
compared with the original, pre-push transaction. -/
theorem topLevel (call : OwnerTransfer (t.bpfTopLevel instr index) instr)
    (env : ExecEnv) (rp : ReadyProgram) (cu : Nat)
    (empty : t.stack = []) (room : t.trace.size < maxInstructionTraceLength)
    (target : env.bpfTarget? (t.topLevelContext instr index) instr = some (rp, false))
    (flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg)
    (code : OwnerCode.Matches rp.program) (heap : env.heapSize ≤ heapMax)
    (fuel : heapCost env.heapSize + 76 ≤ cu) (budget : t.resizeDelta ≤ maxAccountDataAllocsPerTxn)
    (signed : call.authority.arg.isSigner = true) (positive : call.amount ≠ 0)
    (enough : call.amount ≤ call.sourceBalance) (cap : Ledger.total call.program call.mint t.accounts < 2^64) :
    let result := executeTopLevel env t instr cu index
    result.result = .ok () ∧ result.cu = cu-heapCost env.heapSize-76 ∧ result.unmodelled = none ∧
      result.txn = {t.beginTopLevel instr index with accounts := result.txn.accounts, returnData := {}, stack := []} ∧
      call.Receipt result.txn.accounts ∧
      ∀ mint, Ledger.total call.program mint result.txn.accounts = Ledger.total call.program mint t.accounts := by
  let vm := t.bpfTopLevel instr index
  let invoke := executeInstrN (maxInstructionStackDepth-1) env
  let out := bpfExecute invoke env vm instr cu rp false
  obtain ⟨_, _, inv⟩ := call.supply_of_total (by rw [Ledger.total_bpfTopLevel]; exact cap)
  obtain ⟨ok, cost, modeled, sr, bytes, serialized, e⟩ :=
    call.execute invoke env rp cu flat code heap fuel (by rw [TxnCtx.bpfTopLevel_resizeDelta]; exact budget)
      signed positive enough inv
  have stack : out.txn.stack = vm.stack := by
    have eq := congrArg TxnCtx.stack e.accounts.context
    exact eq
  have ran := executeTopLevel_bpf_ok empty call.before_program room target out rfl ok stack
    (e.accounts.observe Account.lamports (fun _ _ => rfl))
  rw [ran]
  refine ⟨ok, cost, modeled, ?_, e.receipt serialized, fun mint => (e.totals serialized mint).trans
    (Ledger.total_bpfTopLevel ..)⟩
  have ctx := congrArg (fun x : TxnCtx => {x with stack := []}) e.accounts.context
  have setup := t.bpfTopLevel_context instr index
  exact ctx.trans (congrArg (fun x : TxnCtx => {x with accounts := out.txn.accounts, stack := []}) setup)

/-- A signed zero transfer performs no program writes. The runtime still
records the instruction, clears return data and updates the instructions sysvar. -/
theorem topLevel_zero (call : OwnerTransfer (t.bpfTopLevel instr index) instr)
    (env : ExecEnv) (rp : ReadyProgram) (cu : Nat)
    (empty : t.stack = []) (room : t.trace.size < maxInstructionTraceLength)
    (target : env.bpfTarget? (t.topLevelContext instr index) instr = some (rp, false))
    (flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg)
    (code : OwnerCode.Matches rp.program) (heap : env.heapSize ≤ heapMax) (fuel : heapCost env.heapSize+94 ≤ cu)
    (signed : call.authority.arg.isSigner = true) (zero : call.amount = 0) (token : call.program = Pubkey.tokenProgram) :
    executeTopLevel env t instr cu index = {
      txn := {t.bpfTopLevel instr index with stack := []}
      cu := cu-heapCost env.heapSize-94, result := .ok ()} := by
  have body := call.execute_zero (executeInstrN (maxInstructionStackDepth-1) env) env rp cu flat code heap fuel signed zero token
  exact executeTopLevel_bpf_ok empty call.before_program room target _ body rfl rfl (fun _ => rfl)

end OwnerTransfer
end Svm.Examples.PToken
