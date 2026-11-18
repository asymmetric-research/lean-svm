import Svm.Examples.PToken.Ledger
import Svm.Proof.Rollback

/-! Mint supply and balances in a real bank account view. A mint's inventory
can be any enumeration containing every nonzero holder exactly once. -/
namespace Svm.Examples.PToken.Ledger

abbrev AccountLookup := Pubkey → Option Account

def balanceAt (lookup : AccountLookup) (program mint key : Pubkey) : Nat :=
  ((lookup key).map (holding program mint)).getD 0

/-- Supply word from the initialized, program-owned mint record at its address. -/
def issued? (lookup : AccountLookup) (program mint : Pubkey) : Option U64 := do
  let a ← lookup mint
  if a.owner = program ∧ a.data.size = 82 ∧ loadLE a.data 45 1 = 1 then
    some (readU64LE a.data 36)
  else none

def circulating (lookup : AccountLookup) (program mint : Pubkey) (inventory : Array Pubkey) : Nat :=
  AccountTable.total (balanceAt lookup program mint) inventory

/-- A finite accounting of every nonzero holder, equated to the on-chain mint
supply in mathematical natural numbers. Additional zero-balance keys are harmless. -/
structure SupplyAccounted (lookup : AccountLookup) (program mint : Pubkey) (inventory : Array Pubkey) : Prop where
  unique : inventory.toList.Nodup
  complete : ∀ key, key ∉ inventory → balanceAt lookup program mint key = 0
  issued : ∃ supply, issued? lookup program mint = some supply ∧ circulating lookup program mint inventory = supply.toNat

theorem SupplyAccounted.bounded {lookup : AccountLookup} {program mint : Pubkey} {inventory : Array Pubkey}
    (h : SupplyAccounted lookup program mint inventory) : circulating lookup program mint inventory < 2^64 := by
  obtain ⟨supply, _, total⟩ := h.issued
  exact total ▸ supply.toNat_lt

/-- Covers all failing transactions, regardless of instruction type, account
aliases, CPI, mapping mode or how far a program ran before failure. -/
theorem failed_txn_accounts (bank : SlotBank) (tx : Txn)
    (failed : (executeTxn bank.toBank tx).error.isNone = false) :
    (bank.commit tx (executeTxn bank.toBank tx)).programAccounts Pubkey.tokenProgram =
      bank.programAccounts Pubkey.tokenProgram :=
  bank.failed_txn_preserves_program tx Pubkey.tokenProgram (by decide) failed

theorem failed_txn_supply (bank : SlotBank) (tx : Txn) (mint : Pubkey) (inventory : Array Pubkey)
    (failed : (executeTxn bank.toBank tx).error.isNone = false) :
    SupplyAccounted ((bank.commit tx (executeTxn bank.toBank tx)).programAccounts Pubkey.tokenProgram)
        Pubkey.tokenProgram mint inventory ↔
      SupplyAccounted (bank.programAccounts Pubkey.tokenProgram) Pubkey.tokenProgram mint inventory := by
  rw [failed_txn_accounts bank tx failed]

end Svm.Examples.PToken.Ledger
