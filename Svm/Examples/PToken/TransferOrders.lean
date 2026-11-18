import Svm.Proof.TransactionView
import Svm.Examples.PToken.LedgerTransfer

/-! Ordered effects on the bank's token accounts. An order identifies the
endpoints and amount of an instruction. A self-transfer has no ledger entry
on either side because the VM leaves the entire account table unchanged. -/
namespace Svm.Examples.PToken
open Ledger

inductive TransferOrder where
  | transfer (mint source destination : Pubkey) (amount : U64)
  | selfTransfer (account : Pubkey) (amount : U64)
  deriving DecidableEq

namespace TransferOrder

def debit (mint key : Pubkey) : TransferOrder → Nat
  | .transfer m s _ amount => if m = mint ∧ s = key then amount.toNat else 0
  | .selfTransfer .. => 0

def credit (mint key : Pubkey) : TransferOrder → Nat
  | .transfer m _ d amount => if m = mint ∧ d = key then amount.toNat else 0
  | .selfTransfer .. => 0

def Effect (order : TransferOrder) (before after : AccountLookup) : Prop :=
  match order with
  | .transfer m s d amount => TransferEffect before after Pubkey.tokenProgram m s d amount.toNat
  | .selfTransfer .. => after = before

variable {before after : AccountLookup} {order : TransferOrder}

theorem Effect.balance (h : order.Effect before after) (mint key : Pubkey) :
    balanceAt after Pubkey.tokenProgram mint key + order.debit mint key =
      balanceAt before Pubkey.tokenProgram mint key + order.credit mint key := by
  cases order with
  | selfTransfer => simp only [Effect] at h; simp [debit, credit, h]
  | transfer m s d amount =>
    change TransferEffect _ _ _ _ _ _ _ at h
    by_cases sk : s = key
    · subst key
      have ds := Ne.symm h.distinct
      by_cases same : m = mint
      · subst mint; simpa [debit, credit, ds] using h.debit.balances
      · simpa [debit, credit, same] using h.debit.other_mint same
    by_cases dk : d = key
    · subst key
      by_cases same : m = mint
      · subst mint; simpa [debit, credit, sk] using h.credit.balances
      · simpa [debit, credit, same] using h.credit.other_mint same
    simp [debit, credit, sk, dk, balanceAt, h.other key sk dk]

/-- Distinct-account transfers are the only orders that can change account data. -/
def writes (order : TransferOrder) (key : Pubkey) : Prop :=
  match order with
  | .transfer _ s d _ => s = key ∨ d = key
  | .selfTransfer .. => False

theorem Effect.untouched (h : order.Effect before after) (key : Pubkey) (away : ¬ order.writes key) :
    after key = before key := by
  cases order with
  | selfTransfer => rw [show after = before from h]
  | transfer _ _ _ _ =>
    exact (show TransferEffect _ _ _ _ _ _ _ from h).other key (fun eq => away (Or.inl eq)) (fun eq => away (Or.inr eq))

theorem Effect.frame (h : order.Effect before after) (key : Pubkey) :
    AccountDataFrame (ByteFrame.span FlatTransfer.amountOffset 8) (before key) (after key) := by
  cases order with
  | selfTransfer => rw [show after = before from h]; exact .refl ..
  | transfer m s d amount =>
    change TransferEffect _ _ _ _ _ _ _ at h
    by_cases sk : s = key
    · subst key
      obtain ⟨_, _, pre, post, _, frame, _⟩ := h.debit
      rw [pre, post]
      exact .stored frame
    by_cases dk : d = key
    · subst key
      obtain ⟨_, _, pre, post, _, frame, _⟩ := h.credit
      rw [pre, post]
      exact .stored frame
    rw [h.other key sk dk]
    exact .refl ..

theorem Effect.accounted (h : order.Effect before after) {quantities : Pubkey → Option U64}
    (old : AccountedMints before quantities) : AccountedMints after quantities := by
  cases order with
  | selfTransfer => exact (show after = before from h) ▸ old
  | transfer m s d amount =>
    change TransferEffect _ _ _ _ _ _ _ at h
    intro mint n named
    obtain ⟨issued, inventory, complete⟩ := old mint n named
    exact ⟨(h.issued mint).trans issued, _, h.supply complete⟩

end TransferOrder

/-- The actual ordered debits, credits and byte frames between two account
views. Successive orders may reuse any endpoint from preceding orders. -/
inductive TransferBatch (before : AccountLookup) : List TransferOrder → AccountLookup → Prop
  | nil : TransferBatch before [] before
  | snoc {orders order mid after} : TransferBatch before orders mid → order.Effect mid after →
      TransferBatch before (orders ++ [order]) after

namespace TransferBatch
variable {before after : AccountLookup} {orders : List TransferOrder}

/-- Per mint and address, closing balance plus authorized debits equals
opening balance plus authorized credits, measured in natural numbers. -/
theorem balance (h : TransferBatch before orders after) (mint key : Pubkey) :
    balanceAt after Pubkey.tokenProgram mint key + (orders.map (TransferOrder.debit mint key)).sum =
      balanceAt before Pubkey.tokenProgram mint key + (orders.map (TransferOrder.credit mint key)).sum := by
  induction h with
  | nil => rfl
  | snoc _ step ih =>
    have moved := step.balance mint key
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

theorem accounted (h : TransferBatch before orders after) {quantities : Pubkey → Option U64}
    (old : AccountedMints before quantities) : AccountedMints after quantities := by
  induction h with
  | nil => exact old
  | snoc _ step ih => exact step.accounted ih

/-- The entire record at a key outside all changing endpoints is identical. -/
theorem untouched (h : TransferBatch before orders after) (key : Pubkey)
    (away : ∀ order ∈ orders, ¬ order.writes key) : after key = before key := by
  induction h with
  | nil => rfl
  | snoc _ step ih =>
    exact (step.untouched key (away _ (by simp))).trans (ih (fun o member => away o (by simp [member])))

/-- Reusing a writable account many times cannot enlarge its byte footprint. -/
theorem frame (h : TransferBatch before orders after) (key : Pubkey) :
    AccountDataFrame (ByteFrame.span FlatTransfer.amountOffset 8) (before key) (after key) := by
  induction h with
  | nil => exact .refl ..
  | snoc _ step ih => exact ih.trans (step.frame key)

theorem live (h : TransferBatch before orders after) (old : AccountTable.Live before) : AccountTable.Live after := by
  intro key acc found
  have lamports := (h.frame key).lamports
  rw [found] at lamports
  cases pre : before key with
  | none => simp [pre] at lamports
  | some original =>
    rw [pre] at lamports
    exact (Option.some.inj lamports) ▸ old key original pre

end TransferBatch
end Svm.Examples.PToken
