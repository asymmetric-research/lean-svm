import Svm.Proof.BankHistory
import Svm.Examples.PToken.OwnerBank
import Svm.Examples.PToken.BatchCheck

/-! Conservation along a finite sequence of actual commits. A tracked mint
has a fixed issued quantity and a complete inventory of its bank holders.
The inventory may grow when a transfer creates a new positive balance. -/
namespace Svm.Examples.PToken.Ledger

/-- Recover the complete, duplicate-free set of holdings and its exact sum
for any tracked mint. The inventory may include zero-balance accounts. -/
theorem BalancesAccounted.balance_sum {b : SlotBank} {quantities : Pubkey → Option U64} {mint : Pubkey} {n : U64}
    (h : BalancesAccounted b quantities) (named : quantities mint = some n) :
    ∃ inventory, SupplyAccounted (b.programAccounts Pubkey.tokenProgram) Pubkey.tokenProgram mint inventory ∧
      circulating (b.programAccounts Pubkey.tokenProgram) Pubkey.tokenProgram mint inventory = n.toNat := by
  obtain ⟨issued, inventory, complete⟩ := h mint n named
  exact ⟨inventory, complete, complete.circulating_of_issued issued⟩

/-- Successful steps have a covered input shape. Any transaction that
returns an error may occur anywhere in the history. A positive transfer
between different accounts draws its bound from a tracked mint. -/
inductive CoveredTxn (quantities : Pubkey → Option U64) (b : SlotBank) (tx : Txn) : Prop
  | failed (error : (executeTxn b.toBank tx).error.isNone = false)
  | owner {a : Admitted} {ix : CompiledInstr}
      (v : SingleOwnerCall b tx a ix (executeTxn b.toBank tx).feePayerLamports)
      (admitted : admitTxn b.toBank tx = .ok a) (single : tx.instrs = #[ix])
      (fuel : heapCost a.budget.heapSize + v.units ≤ a.budget.unitLimit) (enough : v.call.amount ≤ v.call.sourceBalance)
      (tracked : v.call.amount ≠ 0 → ∃ n, quantities v.call.mint = some n)
  | selfTransfer {a : Admitted} {ix : CompiledInstr}
      (v : SingleSelfCall b tx a ix (executeTxn b.toBank tx).feePayerLamports)
      (admitted : admitTxn b.toBank tx = .ok a) (single : tx.instrs = #[ix])
      (fuel : heapCost a.budget.heapSize + SelfPath.units v.call.amount ≤ a.budget.unitLimit)
      (enough : v.call.amount ≤ v.call.balance)
  | batch {a : Admitted} {orders : List TransferOrder}
      (calls : TransferBatchCall b tx a (executeTxn b.toBank tx).feePayerLamports quantities orders)
      (admitted : admitTxn b.toBank tx = .ok a)

/-- A checked transaction can be used directly as one step of a slot history. -/
theorem CoveredTxn.of_checked {quantities : Pubkey → Option U64} {b : SlotBank} {tx : Txn} {orders : List TransferOrder}
    (checked : (checkTransferBatch b tx quantities orders).isSome = true) : CoveredTxn quantities b tx := by
  obtain ⟨cert, _⟩ := Option.isSome_iff_exists.mp checked
  cases err : (executeTxn b.toBank tx).error with
  | some _ => exact .failed (by simp [err])
  | none => exact .batch (cert.on_success rfl err) cert.admission

private theorem BalancesAccounted.of_view {b after : SlotBank} {quantities : Pubkey → Option U64}
    (before : BalancesAccounted b quantities) (same : after.programAccounts Pubkey.tokenProgram = b.programAccounts Pubkey.tokenProgram) :
    BalancesAccounted after quantities := by simpa only [BalancesAccounted, same] using before

theorem CoveredTxn.preserves {b : SlotBank} {tx : Txn} {quantities : Pubkey → Option U64}
    (covered : CoveredTxn quantities b tx) (live : b.Live) (initial : BalancesAccounted b quantities) :
    BalancesAccounted (b.commitAccounts tx.numSignatures (executeTxn b.toBank tx)) quantities := by
  cases covered with
  | failed err => exact initial.of_view (failed_txn_accounts b tx err)
  | batch calls admitted =>
    cases err : (executeTxn b.toBank tx).error with
    | some _ => exact initial.of_view (failed_txn_accounts b tx (by simp [err]))
    | none => exact (calls.committed admitted rfl err live initial).2.2.accounted initial
  | selfTransfer v admitted single fuel enough =>
    have step := SingleSelfCall.outcome v admitted rfl single live fuel enough
    exact initial.of_view (step.1 Pubkey.tokenProgram (by decide))
  | owner v admitted single fuel enough tracked =>
    have funds : ∃ keys, v.call.amount ≠ 0 →
        SupplyAccounted (b.programAccounts v.call.program) v.call.program v.call.mint keys := by
      by_cases zero : v.call.amount = 0
      · exact ⟨#[], fun pos => (pos zero).elim⟩
      · obtain ⟨n, named⟩ := tracked zero
        obtain ⟨keys, holds⟩ := (initial _ n named).2
        exact ⟨keys, fun _ => by simpa only [v.token] using holds⟩
    obtain ⟨keys, bound⟩ := funds
    have step := SingleOwnerCall.outcome v admitted rfl single live fuel enough bound
    cases err : (executeTxn b.toBank tx).error with
    | some e => exact initial.of_view (failed_txn_accounts b tx (by simp [err]))
    | none =>
      rw [err] at step
      have effect := step.2.2
      rw [v.token] at effect
      intro mint n named
      obtain ⟨issued, oldKeys, old⟩ := initial mint n named
      exact ⟨(effect.issued mint).trans issued, _, effect.supply old⟩

/-- The quantities are fixed once, at the initial bank. Execution derives
the supply bound needed by each later transfer from the preceding commit. -/
theorem executeBlockTxns_preserves {b : SlotBank} {txs : List Txn} {quantities : Pubkey → Option U64}
    (covered : EveryTxn (CoveredTxn quantities) b txs) (live : b.Live) (initial : BalancesAccounted b quantities)
    {last os} (run : executeBlockTxns b txs = .ok (last, os)) :
    BalancesAccounted last quantities := by
  have result := covered.preserves (P := fun bank => bank.Live ∧ BalancesAccounted bank quantities) ⟨live, initial⟩
    (fun bank tx next h pre hc => ⟨pre.1.commit hc, (h.preserves pre.1 pre.2).of_view
      (SlotBank.commit_ok_programAccounts hc _)⟩) run
  exact result.2

end Svm.Examples.PToken.Ledger
