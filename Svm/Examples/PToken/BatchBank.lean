import Svm.Proof.InstructionHistory
import Svm.Examples.PToken.BatchInstruction

/-! A transaction can contain any finite sequence of the verified ordinary
transfers. At each instruction the bank-visible table contains earlier
writes. The transaction either commits the ordered effects together or
preserves all token accounts through rollback. -/
namespace Svm.Examples.PToken
open Ledger

def TransferOrder.totalCharge (heap : Nat) (orders : List TransferOrder) : Nat :=
  (orders.map (TransferOrder.charge heap)).sum

/-- Inputs for the actual instruction loop. Compute and trace space are
bounded once for the transaction. The instruction descriptions bind each
wire amount and resolved account to the order at that index. -/
structure TransferBatchCall (b : SlotBank) (tx : Txn) (a : Admitted) (fee : Nat)
    (quantities : Pubkey → Option U64) (orders : List TransferOrder) : Prop where
  length : orders.length = tx.instrs.size
  traceRoom : orders.length ≤ maxInstructionTraceLength
  fuel : TransferOrder.totalCharge a.budget.heapSize orders ≤ a.budget.unitLimit
  instructions :
    let start := a.instructionContext tx fee
    let env := a.executionEnv b.toBank start.accounts
    EveryInstruction env tx a.writable (fun t _ i ix => ∃ order, orders[i]? = some order ∧
      CoveredTransfer quantities env tx a t i ix order) start a.budget.unitLimit 0 tx.instrs.size

namespace TransferBatchCall
variable {b : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    {quantities : Pubkey → Option U64} {orders : List TransferOrder}

/-- Every covered wire debit names an authority that signed the transaction
and matches the owner field in the source seen at that instruction. -/
theorem authorized {fee : Nat} (batch : TransferBatchCall b tx a fee quantities orders) :
    let start := a.instructionContext tx fee
    EveryInstruction (a.executionEnv b.toBank start.accounts) tx a.writable
      (fun t _ i ix => ∃ order, orders[i]? = some order ∧ order.Authorized tx a t i ix)
      start a.budget.unitLimit 0 tx.instrs.size :=
  batch.instructions.imp fun _ _ _ _ ⟨_, named, covered⟩ => ⟨_, named, covered.authorized⟩

/-- Loop invariant. The prefix determines the exact account effects, and
remaining units pay for the suffix with the original unused budget left over. -/
private structure Running (b : SlotBank) (a : Admitted) (orders : List TransferOrder)
    (index : Nat) (t : TxnCtx) (cu : Nat) : Prop where
  keys : t.keys = a.keys
  stack : t.stack = []
  trace : t.trace.size = index
  resize : t.resizeDelta ≤ maxAccountDataAllocsPerTxn
  units : cu = TransferOrder.totalCharge a.budget.heapSize (orders.drop index) +
    (a.budget.unitLimit - TransferOrder.totalCharge a.budget.heapSize orders)
  effects : TransferBatch (b.programAccounts Pubkey.tokenProgram) (orders.take index)
    (a.programView b Pubkey.tokenProgram t.accounts)

private theorem Running.next {env : ExecEnv} {t : TxnCtx} {index cu : Nat} {ix : CompiledInstr} {order : TransferOrder}
    (pre : Running b a orders index t cu) (admitted : admitTxn b.toBank tx = .ok a)
    (heap : env.heapSize = a.budget.heapSize) (room : orders.length ≤ maxInstructionTraceLength)
    (initial : BalancesAccounted b quantities) (atIndex : orders[index]? = some order)
    (covered : CoveredTransfer quantities env tx a t index ix order) :
    let out := executeTopLevel env t (tx.instrInfo a.writable ix) cu index
    out.unmodelled = none ∧ out.result = .ok () ∧ Running b a orders (index+1) out.txn out.cu := by
  obtain ⟨bound, named⟩ := List.getElem?_eq_some_iff.mp atIndex
  have remaining := pre.units
  rw [List.drop_eq_getElem_cons bound, named] at remaining
  change cu = order.charge a.budget.heapSize + TransferOrder.totalCharge _ (orders.drop (index+1)) + _ at remaining
  have fuel : order.charge env.heapSize ≤ cu := by rw [heap]; omega
  have ran := covered.execute admitted pre.keys pre.stack (pre.trace ▸ Nat.lt_of_lt_of_le bound room) pre.resize
    cu fuel (pre.effects.accounted initial)
  refine ⟨ran.modeled, ran.ok, ⟨(congrArg TxnCtx.keys ran.context).trans pre.keys,
    congrArg TxnCtx.stack ran.context, ?_, ?_, ?_, ?_⟩⟩
  · have tr := congrArg (fun ctx : TxnCtx => ctx.trace.size) ran.context
    simpa only [TxnCtx.beginTopLevel, Array.size_push, pre.trace] using tr
  · exact (congrArg TxnCtx.resizeDelta ran.context) ▸ pre.resize
  · rw [ran.cost, heap]
    omega
  · simpa only [List.take_add_one, atIndex, Option.toList_some] using pre.effects.snoc ran.effect

/-- The actual successful commit has precisely the ordered account effects.
No per-instruction overflow bound, intermediate inventory or claimed execution
outcome is an input. -/
theorem committed (batch : TransferBatchCall b tx a o.feePayerLamports quantities orders)
    (admitted : admitTxn b.toBank tx = .ok a) (actual : executeTxn b.toBank tx = o) (ok : o.error = none)
    (live : b.Live) (initial : BalancesAccounted b quantities) :
    o.unmodelled = none ∧ o.computeUnitsLeft = a.budget.unitLimit - TransferOrder.totalCharge a.budget.heapSize orders ∧
    TransferBatch (b.programAccounts Pubkey.tokenProgram) orders ((b.commitAccounts tx.numSignatures o).programAccounts Pubkey.tokenProgram) := by
  obtain ⟨a', found, success⟩ := executeTxn_success actual ok
  obtain rfl := Except.ok.inj (found.symm.trans admitted)
  let start := a'.instructionContext tx o.feePayerLamports
  have atStart : Running b a' orders 0 start a'.budget.unitLimit := by
    refine ⟨rfl, rfl, rfl, (by decide : (0 : Int) ≤ maxAccountDataAllocsPerTxn), ?_, ?_⟩
    · simp only [List.drop_zero]
      have fuel := batch.fuel
      omega
    · simp only [List.take_zero, start, success.initialView admitted (by decide : Pubkey.tokenProgram ≠ Pubkey.systemProgram)]
      exact .nil
  have result := batch.instructions.preserves (P := Running b a' orders) (by simp) atStart
    (fun _ _ _ _ _ ⟨_, slot, covered⟩ pre => pre.next admitted rfl batch.traceRoom initial slot covered)
  let final := a'.execution b.toBank tx o.feePayerLamports
  change Running b a' orders (0 + tx.instrs.size) final.1 final.2.1 ∧ _ ∧ final.2.2.2 = none at result
  simp only [Nat.zero_add, ← batch.length] at result
  have effects : TransferBatch (b.programAccounts Pubkey.tokenProgram) orders (a'.programView b Pubkey.tokenProgram o.after) := by
    rw [success.after]
    simpa only [List.take_length] using result.1.effects
  have committedView := success.commitView admitted ok (effects.live (live.programAccounts _))
  refine ⟨success.modeled.trans result.2.2, success.units.trans ?_, committedView ▸ effects⟩
  simpa only [List.drop_length, TransferOrder.totalCharge, List.map_nil, List.sum_nil, Nat.zero_add] using result.1.units

/-- A failure at any point, including post-execution rent checks, rolls
back the whole batch. Success exposes the committed ordered effects. -/
theorem outcome (batch : TransferBatchCall b tx a o.feePayerLamports quantities orders)
    (admitted : admitTxn b.toBank tx = .ok a) (actual : executeTxn b.toBank tx = o)
    (live : b.Live) (initial : BalancesAccounted b quantities) :
    match o.error with
    | some _ => (b.commitAccounts tx.numSignatures o).programAccounts Pubkey.tokenProgram = b.programAccounts Pubkey.tokenProgram
    | none => o.unmodelled = none ∧ o.computeUnitsLeft = a.budget.unitLimit - TransferOrder.totalCharge a.budget.heapSize orders ∧
        TransferBatch (b.programAccounts Pubkey.tokenProgram) orders ((b.commitAccounts tx.numSignatures o).programAccounts Pubkey.tokenProgram) := by
  cases err : o.error with
  | none => exact batch.committed admitted actual err live initial
  | some e =>
    subst o
    exact failed_txn_accounts b tx (by simp [err])

end TransferBatchCall
end Svm.Examples.PToken
