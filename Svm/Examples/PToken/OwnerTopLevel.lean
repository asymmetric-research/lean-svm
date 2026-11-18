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

/-- Metered VM instructions on the ordinary transfer path, excluding heap setup. -/
def units (amount : U64) : Nat := if amount = 0 then 94 else 76

/-- Status and account-level effects visible to the next instruction. -/
structure TopLevelResult (call : OwnerTransfer (t.bpfTopLevel instr index) instr) (result : InstrOutcome)
    (remaining : Nat) : Prop where
  ok : result.result = .ok ()
  cost : result.cu = remaining
  modeled : result.unmodelled = none
  context : result.txn = {t.beginTopLevel instr index with accounts := result.txn.accounts, returnData := {}, stack := []}
  accounts : call.Receipt result.txn.accounts
  totals : ∀ mint, Ledger.total call.program mint result.txn.accounts = Ledger.total call.program mint t.accounts

/-- A successful, positive transfer as executed by the real dispatcher. The
receipt refers to the accounts after the sysvar mark. Every mint's total is
compared with the original, pre-push transaction. -/
theorem topLevel_of_pair (call : OwnerTransfer (t.bpfTopLevel instr index) instr)
    (env : ExecEnv) (rp : ReadyProgram) (cu : Nat)
    (empty : t.stack = []) (room : t.trace.size < maxInstructionTraceLength)
    (target : env.bpfTarget? (t.topLevelContext instr index) instr = some (rp, false))
    (flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg)
    (code : OwnerCode.Matches rp.program) (heap : env.heapSize ≤ heapMax)
    (fuel : heapCost env.heapSize + 76 ≤ cu) (budget : t.resizeDelta ≤ maxAccountDataAllocsPerTxn)
    (signed : call.authority.arg.isSigner = true) (positive : call.amount ≠ 0)
    (enough : call.amount ≤ call.sourceBalance) (pair : call.sourceBalance.toNat + call.destBalance.toNat < 2^64) :
    call.TopLevelResult (executeTopLevel env t instr cu index) (cu-heapCost env.heapSize-76) := by
  let vm := t.bpfTopLevel instr index
  let invoke := executeInstrN (maxInstructionStackDepth-1) env
  let out := bpfExecute invoke env vm instr cu rp false
  let held := call.sourceBalance.toNat + call.destBalance.toNat
  have inv : SupplyInvariant call.sourceBalance call.destBalance (UInt64.ofNat held) 0 := by
    simp only [SupplyInvariant, Nat.add_zero, UInt64.toNat_ofNat', Nat.mod_eq_of_lt pair, held]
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

/-- The loaded total is a sufficient bound when no bank inventory is in scope. -/
theorem topLevel (call : OwnerTransfer (t.bpfTopLevel instr index) instr)
    (env : ExecEnv) (rp : ReadyProgram) (cu : Nat)
    (empty : t.stack = []) (room : t.trace.size < maxInstructionTraceLength)
    (target : env.bpfTarget? (t.topLevelContext instr index) instr = some (rp, false))
    (flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg)
    (code : OwnerCode.Matches rp.program) (heap : env.heapSize ≤ heapMax)
    (fuel : heapCost env.heapSize + 76 ≤ cu) (budget : t.resizeDelta ≤ maxAccountDataAllocsPerTxn)
    (signed : call.authority.arg.isSigner = true) (positive : call.amount ≠ 0)
    (enough : call.amount ≤ call.sourceBalance) (cap : Ledger.total call.program call.mint t.accounts < 2^64) :
    call.TopLevelResult (executeTopLevel env t instr cu index) (cu-heapCost env.heapSize-76) := by
  obtain ⟨supply, rest, inv⟩ := call.supply_of_total (by rw [Ledger.total_bpfTopLevel]; exact cap)
  have bounded := supply.toNat_lt
  unfold SupplyInvariant at inv
  exact call.topLevel_of_pair env rp cu empty room target flat code heap fuel budget signed positive enough (by omega)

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

/-- A canonical owner transfer at the actual loader-selected image. Fields
describe the input and the image. Execution and its effects are derived. -/
structure OwnerInvocation (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (index : Nat) where
  call : OwnerTransfer (t.bpfTopLevel instr index) instr
  image : ReadyProgram
  selected : env.bpfTarget? (t.topLevelContext instr index) instr = some (image, false)
  code : OwnerCode.Matches image.program
  flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg
  heap : env.heapSize ≤ heapMax
  token : call.program = Pubkey.tokenProgram
  signed : call.authority.arg.isSigner = true

namespace OwnerInvocation
variable {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {index : Nat}

abbrev units (v : OwnerInvocation env t instr index) : Nat := OwnerTransfer.units v.call.amount

theorem run (v : OwnerInvocation env t instr index) (cu : Nat) (empty : t.stack = [])
    (room : t.trace.size < maxInstructionTraceLength) (fuel : heapCost env.heapSize + v.units ≤ cu)
    (budget : t.resizeDelta ≤ maxAccountDataAllocsPerTxn) (enough : v.call.amount ≤ v.call.sourceBalance)
    (pair : v.call.amount ≠ 0 → v.call.sourceBalance.toNat + v.call.destBalance.toNat < 2^64) :
    v.call.TopLevelResult (executeTopLevel env t instr cu index) (cu-heapCost env.heapSize-v.units) := by
  by_cases zero : v.call.amount = 0
  · simp only [units, OwnerTransfer.units, zero, ite_true] at fuel ⊢
    rw [v.call.topLevel_zero env v.image cu empty room v.selected v.flat v.code v.heap fuel v.signed zero v.token]
    refine ⟨rfl, rfl, rfl, ?_, v.call.receipt_zero zero, Ledger.total_bpfTopLevel t instr index v.call.program⟩
    exact congrArg (fun x : TxnCtx => {x with stack := []}) (t.bpfTopLevel_context instr index)
  · simp only [units, OwnerTransfer.units, ite_eq_right zero] at fuel ⊢
    exact v.call.topLevel_of_pair env v.image cu empty room v.selected v.flat v.code v.heap fuel budget
      v.signed zero enough (pair zero)

end OwnerInvocation
end Svm.Examples.PToken
