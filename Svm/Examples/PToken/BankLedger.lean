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

/-- Mint accounting over the bank itself, with no caller-supplied holder list. -/
def bankCirculating (b : SlotBank) (program mint : Pubkey) : Nat :=
  circulating (b.programAccounts program) program mint b.accounts.keys.toArray

private theorem bankComplete (b : SlotBank) (program mint k : Pubkey) (missing : k ∉ b.accounts.keys.toArray) :
    balanceAt (b.programAccounts program) program mint k = 0 := by
  have absent : b.account k = none := by
    cases h : b.account k with
    | none => rfl
    | some a =>
      exact False.elim (missing (by simpa using (b.accounts.mem_keys k).mpr (by simp [h])))
  simp [balanceAt, SlotBank.programAccounts, absent]

theorem bankSupplyAccounted_iff (b : SlotBank) (program mint : Pubkey) :
    SupplyAccounted (b.programAccounts program) program mint b.accounts.keys.toArray ↔
      ∃ supply, issued? (b.programAccounts program) program mint = some supply ∧
        bankCirculating b program mint = supply.toNat := by
  exact ⟨(·.issued), fun issued => ⟨by simpa using b.accounts.nodup_keys, bankComplete b program mint, issued⟩⟩

theorem SupplyAccounted.bounded {lookup : AccountLookup} {program mint : Pubkey} {inventory : Array Pubkey}
    (h : SupplyAccounted lookup program mint inventory) : circulating lookup program mint inventory < 2^64 := by
  obtain ⟨supply, _, total⟩ := h.issued
  exact total ▸ supply.toNat_lt

/-- For a mint with an observed issued quantity, a complete inventory sums
to that quantity as a natural number. -/
theorem SupplyAccounted.circulating_of_issued {lookup : AccountLookup} {program mint : Pubkey}
    {inventory : Array Pubkey} {n : U64} (h : SupplyAccounted lookup program mint inventory)
    (quantity : issued? lookup program mint = some n) : circulating lookup program mint inventory = n.toNat := by
  obtain ⟨supply, issued, total⟩ := h.issued
  obtain rfl := Option.some.inj (issued.symm.trans quantity)
  exact total

/-- The precondition for exact minting and burning at one holder. A complete
inventory covers zero-balance holders even if their address is absent. -/
theorem SupplyAccounted.balance_le_issued {lookup : AccountLookup} {program mint key : Pubkey}
    {inventory : Array Pubkey} {supply : U64} (h : SupplyAccounted lookup program mint inventory)
    (issued : issued? lookup program mint = some supply) :
    balanceAt lookup program mint key ≤ supply.toNat := by
  rw [← h.circulating_of_issued issued]
  by_cases listed : key ∈ inventory
  · exact AccountTable.member_le_total _ listed
  · rw [h.complete key listed]
    exact Nat.zero_le _

/-- Chosen mints have the recorded quantities and a complete holder inventory
in this lookup. The lookup can describe the bank or an in-flight transaction. -/
def AccountedMints (lookup : AccountLookup) (quantities : Pubkey → Option U64) : Prop :=
  ∀ mint n, quantities mint = some n →
    issued? lookup Pubkey.tokenProgram mint = some n ∧
    ∃ inventory, SupplyAccounted lookup Pubkey.tokenProgram mint inventory

/-- The bank's tracked mint quantities and complete circulating holdings. -/
abbrev BalancesAccounted (b : SlotBank) (quantities : Pubkey → Option U64) : Prop :=
  AccountedMints (b.programAccounts Pubkey.tokenProgram) quantities

/-- The invariant used by the transaction-history proofs can equivalently
be checked directly on the finite bank, without existential inventories. -/
theorem balancesAccounted_iff (b : SlotBank) (quantities : Pubkey → Option U64) :
    BalancesAccounted b quantities ↔ ∀ mint n, quantities mint = some n →
      issued? (b.programAccounts Pubkey.tokenProgram) Pubkey.tokenProgram mint = some n ∧
      bankCirculating b Pubkey.tokenProgram mint = n.toNat := by
  constructor
  · intro h mint n named
    obtain ⟨issued, keys, acct⟩ := h mint n named
    refine ⟨issued, Eq.trans ?_ (acct.circulating_of_issued issued)⟩
    exact AccountTable.total_eq_of_support _ _ keys (by simpa using b.accounts.nodup_keys) acct.unique
      (bankComplete b Pubkey.tokenProgram mint) acct.complete
  · intro h mint n named
    obtain ⟨issued, sum⟩ := h mint n named
    exact ⟨issued, _, (bankSupplyAccounted_iff ..).mpr ⟨n, issued, sum⟩⟩

/-- Covers all failing transactions, regardless of instruction type, account
aliases, CPI, mapping mode or how far a program ran before failure. -/
theorem failed_txn_accounts (bank : SlotBank) (tx : Txn)
    {o} (ran : executeTxn bank.toBank tx = .ok o) (failed : o.error.isNone = false) :
    (bank.commitAccounts tx.numSignatures o).programAccounts Pubkey.tokenProgram =
      bank.programAccounts Pubkey.tokenProgram :=
  bank.failed_txn_preserves_program tx Pubkey.tokenProgram ran (by decide) failed

theorem failed_txn_supply (bank : SlotBank) (tx : Txn) (mint : Pubkey) (inventory : Array Pubkey)
    {o} (ran : executeTxn bank.toBank tx = .ok o) (failed : o.error.isNone = false)
    {next : SlotBank} (hc : bank.commit tx o = .ok next) :
    SupplyAccounted (next.programAccounts Pubkey.tokenProgram)
        Pubkey.tokenProgram mint inventory ↔
      SupplyAccounted (bank.programAccounts Pubkey.tokenProgram) Pubkey.tokenProgram mint inventory := by
  rw [SlotBank.commit_ok_programAccounts hc, failed_txn_accounts bank tx ran failed]

end Svm.Examples.PToken.Ledger
