import Svm.Examples.PToken.BankLedger

/-! Conservation on finite inventories of bank addresses. A recipient can
have had no tokens and need not have appeared in the original inventory. -/
namespace Svm.Examples.PToken.Ledger
open FlatTransfer

variable {before after : AccountLookup} {program mint source destination : Pubkey} {amount : Nat}

theorem SupplyAccounted.insertKey {inventory : Array Pubkey} (h : SupplyAccounted before program mint inventory)
    (key : Pubkey) : SupplyAccounted before program mint (AccountTable.insertKey inventory key) := by
  refine ⟨AccountTable.nodup_insertKey h.unique _, ?_, ?_⟩
  · intro k missing
    exact h.complete k (fun member => missing (AccountTable.mem_insertKey.mpr (Or.inl member)))
  · obtain ⟨supply, issued, sum⟩ := h.issued
    exact ⟨supply, issued, (AccountTable.total_insertKey _ _ _ (h.complete key)).trans sum⟩

/-- Derive the bound for unchecked destination addition from the actual
mint supply and the two bank addresses, even when either balance is zero. -/
theorem SupplyAccounted.pair_bound {inventory : Array Pubkey} (h : SupplyAccounted before program mint inventory)
    (apart : source ≠ destination) :
    balanceAt before program mint source + balanceAt before program mint destination < 2^64 := by
  let keys := AccountTable.insertKey (AccountTable.insertKey inventory source) destination
  have all := (h.insertKey source).insertKey destination
  have sm : source ∈ keys := by simp [keys]
  have dm : destination ∈ keys := by simp [keys]
  obtain ⟨i, s⟩ := Array.mem_iff_getElem?.mp sm
  obtain ⟨j, d⟩ := Array.mem_iff_getElem?.mp dm
  have distinct : i ≠ j := by intro ij; subst j; exact apart (Option.some.inj (s.symm.trans d))
  exact Nat.lt_of_le_of_lt (AccountTable.pair_le_total _ distinct s d) all.bounded

/-- A bank key keeps its token identity, metadata and all data bytes outside
the amount word. The relation specifies the mathematical balance change. -/
def AmountUpdate (before after : AccountLookup) (program mint key : Pubkey) (rel : Nat → Nat → Prop) : Prop :=
  ∃ a data, before key = some a ∧ after key = some {a with data} ∧ TokenAccount a program mint ∧
    ByteFrame a.data data (ByteFrame.span amountOffset 8) ∧
    rel (readU64LE a.data amountOffset).toNat (readU64LE data amountOffset).toNat

variable {key : Pubkey} {rel : Nat → Nat → Prop}

theorem AmountUpdate.balances (h : AmountUpdate before after program mint key rel) :
    rel (balanceAt before program mint key) (balanceAt after program mint key) := by
  obtain ⟨a, data, old, new, token, frame, change⟩ := h
  simp only [balanceAt, old, new, Option.map_some, Option.getD_some, holding, token.mintOf,
    (token.after_amount frame).mintOf, ite_true]
  exact change

theorem AmountUpdate.other_mint (h : AmountUpdate before after program mint key rel) {m : Pubkey} (other : mint ≠ m) :
    balanceAt after program m key = balanceAt before program m key := by
  obtain ⟨a, data, old, new, token, frame, _⟩ := h
  simp [balanceAt, old, new, holding, token.mintOf, (token.after_amount frame).mintOf, other]

theorem AmountUpdate.issued (h : AmountUpdate before after program mint key rel) :
    issued? after program key = issued? before program key := by
  obtain ⟨a, data, old, new, token, frame, _⟩ := h
  simp [issued?, old, new, token.length, frame.size_eq, tokenAccountSize]

/-- A transfer observed in the program-owned bank view. The caller can
recover exact balances and frames without knowing about VM addresses. -/
structure TransferEffect (before after : AccountLookup) (program mint source destination : Pubkey) (amount : Nat) : Prop where
  distinct : source ≠ destination
  debit : AmountUpdate before after program mint source (fun old new => new + amount = old)
  credit : AmountUpdate before after program mint destination (fun old new => new = old + amount)
  other : ∀ k, source ≠ k → destination ≠ k → after k = before k

namespace TransferEffect

theorem issued (e : TransferEffect before after program mint source destination amount) (m : Pubkey) :
    issued? after program m = issued? before program m := by
  by_cases s : source = m
  · exact s ▸ e.debit.issued
  by_cases d : destination = m
  · exact d ▸ e.credit.issued
  simp only [issued?, e.other m s d]

/-- Conservation of an inventory already containing both endpoints. Its
other keys can include unrelated mints and zero-balance accounts. -/
theorem circulating_eq (e : TransferEffect before after program mint source destination amount)
    (m : Pubkey) {inventory : Array Pubkey} (unique : inventory.toList.Nodup)
    (s : source ∈ inventory) (d : destination ∈ inventory) :
    circulating after program m inventory = circulating before program m inventory := by
  have change := AccountTable.total_two_keys (balanceAt before program m) (balanceAt after program m)
    unique e.distinct s d (fun k sk dk => by simp only [balanceAt, e.other k sk dk])
  change circulating after program m inventory + _ = circulating before program m inventory + _ at change
  by_cases same : mint = m
  · subst m
    have debit := e.debit.balances
    have credit := e.credit.balances
    omega
  · rw [e.debit.other_mint same, e.credit.other_mint same] at change
    exact Nat.add_right_cancel change

/-- Every mint with a complete accounting before retains it after. The
inventory is enlarged by at most the two transfer addresses. -/
theorem supply (e : TransferEffect before after program mint source destination amount)
    {m : Pubkey} {inventory : Array Pubkey} (h : SupplyAccounted before program m inventory) :
    SupplyAccounted after program m (AccountTable.insertKey (AccountTable.insertKey inventory source) destination) := by
  let keys := AccountTable.insertKey (AccountTable.insertKey inventory source) destination
  have old := (h.insertKey source).insertKey destination
  have s : source ∈ keys := by simp [keys]
  have d : destination ∈ keys := by simp [keys]
  refine ⟨old.unique, ?_, ?_⟩
  · intro k missing
    have keep := e.other k (fun eq => missing (eq ▸ s)) (fun eq => missing (eq ▸ d))
    simpa only [balanceAt, keep] using old.complete k missing
  · obtain ⟨supply, issued, sum⟩ := old.issued
    exact ⟨supply, (e.issued m).trans issued, (e.circulating_eq m old.unique s d).trans sum⟩

end TransferEffect
end Svm.Examples.PToken.Ledger
