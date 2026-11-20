import Svm.Proof.ProgramAccounts
import Svm.Examples.PToken.OwnerTopLevel
import Svm.Examples.PToken.LedgerTransfer

/-! A funded owner transfer at bank commit. The supply bound is taken from
the bank's mint record and holder inventory. -/
namespace Svm.Examples.PToken
open FlatTransfer

/-- The transfer at the actual instruction, privileges, accounts and loader
environment prepared for one admitted transaction. -/
abbrev SingleOwnerCall (b : SlotBank) (tx : Txn) (a : Admitted) (ix : CompiledInstr) (fee : Nat) :=
  let start := a.instructionContext tx fee
  OwnerInvocation (a.executionEnv b.toBank start.accounts) start (tx.instrInfo a.writable ix) 0

namespace SingleOwnerCall
variable {b : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome} {ix : CompiledInstr}

private theorem slots (v : SingleOwnerCall b tx a ix o.feePayerLamports) (success : a.Successful b.toBank tx o)
    (admitted : admitTxn b.toBank tx = .ok a) :
    a.OwnedSlot b v.call.program v.call.source.arg.indexInTxn v.call.source.key v.call.source.account ∧
    a.OwnedSlot b v.call.program v.call.destination.arg.indexInTxn v.call.destination.key v.call.destination.account := by
  have nonSystem : v.call.program ≠ Pubkey.systemProgram := v.token ▸ (by decide)
  exact ⟨success.owned_slot admitted nonSystem ix 0 v.call.source (by simp [v.call.accounts])
            v.call.sourceToken.writable v.call.sourceToken.owned,
         success.owned_slot admitted nonSystem ix 0 v.call.destination (by simp [v.call.accounts])
            v.call.destToken.writable v.call.destToken.owned⟩

/-- Commit a verified transfer's byte frame at its two bank addresses. -/
theorem commit_receipt (v : SingleOwnerCall b tx a ix o.feePayerLamports) (success : a.Successful b.toBank tx o)
    (admitted : admitTxn b.toBank tx = .ok a) (ok : o.error = none) (live : b.Live)
    (receipt : v.call.Receipt o.after) :
    Ledger.TransferEffect (b.programAccounts v.call.program) ((b.commitAccounts tx.numSignatures o).programAccounts v.call.program)
      v.call.program v.call.mint v.call.source.key v.call.destination.key v.call.amount.toNat := by
  obtain ⟨s, d⟩ := v.slots success admitted
  obtain ⟨sd, source, sframe, debit⟩ := receipt.source
  obtain ⟨dd, dest, dframe, credit⟩ := receipt.destination
  refine ⟨v.call.distinct,
    ⟨_, sd, s.original, s.commit_data success admitted ok live sd source, v.call.sourceToken.tokenAccount, sframe, debit⟩,
    ⟨_, dd, d.original, d.commit_data success admitted ok live dd dest, v.call.destToken.tokenAccount, dframe, credit⟩, ?_⟩
  intro k sk dk
  apply success.commit_unchanged_key admitted ok live (tx.instrInfo a.writable ix) 0 (v.token ▸ (by decide)) k
  intro i key
  apply receipt.other i
  · intro equal
    exact sk (Option.some.inj (s.named.symm.trans (equal ▸ key)))
  · intro equal
    exact dk (Option.some.inj (d.named.symm.trans (equal ▸ key)))

/-- Exact debit, credit, bystander protection and compute cost for the actual
successful transaction. The two balances fit because their physical bank
keys belong to a mint with a complete 64-bit accounting. -/
theorem committed (v : SingleOwnerCall b tx a ix o.feePayerLamports)
    (admitted : admitTxn b.toBank tx = .ok a) (actual : executeTxn b.toBank tx = o) (ok : o.error = none)
    (single : tx.instrs = #[ix]) (live : b.Live)
    (fuel : heapCost a.budget.heapSize + v.units ≤ a.budget.unitLimit) (enough : v.call.amount ≤ v.call.sourceBalance)
    {inventory : Array Pubkey} (supply : v.call.amount ≠ 0 →
      Ledger.SupplyAccounted (b.programAccounts v.call.program) v.call.program v.call.mint inventory) :
    o.unmodelled = none ∧ o.computeUnitsLeft = a.budget.unitLimit-heapCost a.budget.heapSize-v.units ∧
    Ledger.TransferEffect (b.programAccounts v.call.program) ((b.commitAccounts tx.numSignatures o).programAccounts v.call.program)
      v.call.program v.call.mint v.call.source.key v.call.destination.key v.call.amount.toNat := by
  obtain ⟨a', found, success⟩ := executeTxn_success actual ok
  have same : a' = a := Except.ok.inj (found.symm.trans admitted)
  subst a'
  obtain ⟨s, d⟩ := v.slots success admitted
  have pair (positive : v.call.amount ≠ 0) : v.call.sourceBalance.toNat + v.call.destBalance.toNat < 2^64 := by
    have bound := (supply positive).pair_bound v.call.distinct
    simpa only [Ledger.balanceAt, s.original, d.original, Option.map_some, Option.getD_some, Ledger.holding,
      v.call.sourceToken.tokenAccount.mintOf, v.call.destToken.tokenAccount.mintOf, ite_true] using bound
  have top := v.run a.budget.unitLimit rfl (by decide : 0 < maxInstructionTraceLength) fuel
    (by decide : (0 : Int) ≤ maxAccountDataAllocsPerTxn) enough pair
  obtain ⟨post, cost, gap⟩ := a.execution_single b.toBank tx o.feePayerLamports ix single
  exact ⟨success.modeled.trans (gap.trans top.modeled), success.units.trans (cost.trans top.cost),
    v.commit_receipt success admitted ok live (by rw [success.after, post]; exact top.accounts)⟩

/-- Both possible bank outcomes of the covered transaction. An error at any
stage preserves the entire program-owned map. Success commits the transfer. -/
theorem outcome (v : SingleOwnerCall b tx a ix o.feePayerLamports)
    (admitted : admitTxn b.toBank tx = .ok a) (actual : executeTxn b.toBank tx = o)
    (single : tx.instrs = #[ix]) (live : b.Live)
    (fuel : heapCost a.budget.heapSize + v.units ≤ a.budget.unitLimit) (enough : v.call.amount ≤ v.call.sourceBalance)
    {inventory : Array Pubkey} (supply : v.call.amount ≠ 0 →
      Ledger.SupplyAccounted (b.programAccounts v.call.program) v.call.program v.call.mint inventory) :
    match o.error with
    | some _ => (b.commitAccounts tx.numSignatures o).programAccounts v.call.program = b.programAccounts v.call.program
    | none => o.unmodelled = none ∧ o.computeUnitsLeft = a.budget.unitLimit-heapCost a.budget.heapSize-v.units ∧
        Ledger.TransferEffect (b.programAccounts v.call.program) ((b.commitAccounts tx.numSignatures o).programAccounts v.call.program)
          v.call.program v.call.mint v.call.source.key v.call.destination.key v.call.amount.toNat := by
  cases err : o.error with
  | none => exact v.committed admitted actual err single live fuel enough supply
  | some e =>
    subst o
    exact b.failed_txn_preserves_program tx v.call.program (v.token ▸ (by decide)) (by simp [err])

/-- Bank-wide preservation for any mint with an accounting before execution,
including failures and post-execution rent checks. A new holder is included
even if its prior balance was zero. -/
theorem preserves_supply (v : SingleOwnerCall b tx a ix o.feePayerLamports)
    (admitted : admitTxn b.toBank tx = .ok a) (actual : executeTxn b.toBank tx = o)
    (single : tx.instrs = #[ix]) (live : b.Live)
    (fuel : heapCost a.budget.heapSize + v.units ≤ a.budget.unitLimit) (enough : v.call.amount ≤ v.call.sourceBalance)
    {funds inventory : Array Pubkey} (supply : v.call.amount ≠ 0 →
      Ledger.SupplyAccounted (b.programAccounts v.call.program) v.call.program v.call.mint funds)
    {mint : Pubkey} (old : Ledger.SupplyAccounted (b.programAccounts v.call.program) v.call.program mint inventory) :
    Ledger.SupplyAccounted ((b.commitAccounts tx.numSignatures o).programAccounts v.call.program) v.call.program mint
      (AccountTable.insertKey (AccountTable.insertKey inventory v.call.source.key) v.call.destination.key) := by
  have result := v.outcome admitted actual single live fuel enough supply
  cases err : o.error with
  | none =>
    rw [err] at result
    exact result.2.2.supply old
  | some e =>
    rw [err] at result
    rw [result]
    exact (old.insertKey _).insertKey _

end SingleOwnerCall
end Svm.Examples.PToken
