import Refinement.BankEffects
import Svm.Examples.PToken.LedgerTransfer

/-! Discharge the arithmetic bounds of the six committed effects with the
actual on-chain mint supply and the bank's complete holder inventory. -/
set_option autoImplicit false
namespace Svm.Examples.PToken.Pinned
open Svm.VMRefinement
open ProofVM.Examples.PToken.Any (FundsInstruction)
open Ledger

def Holds (b : SlotBank) (program mint key : Pubkey) : Prop :=
  ∃ a, b.account key = some a ∧ TokenAccount a program mint

/-- Which opening bank accounts the caller is tracking for this mint.
Membership of a holder permits frozen accounts and a zero balance. -/
def Tracks (b : SlotBank) (program mint left right : Pubkey) : FundsInstruction → Prop
  | .transfer | .transferChecked => Holds b program mint left ∧ Holds b program mint right
  | .mintTo | .mintToChecked => left = mint ∧ Holds b program mint right
  | .burn | .burnChecked => Holds b program mint left ∧ right = mint

/-- Exact natural-number effects, counting a self-transfer's holder once. -/
def AccountedEffect (op : FundsInstruction) (same : Prop) (first last first' last' amount : Nat) : Prop :=
  match op with
  | .transfer | .transferChecked =>
    amount ≤ first ∧ (same → first' = first) ∧ (¬same → first'+amount = first ∧ last' = last+amount)
  | .mintTo | .mintToChecked => last' = last+amount ∧ first' = first+amount
  | .burn | .burnChecked => first'+amount = first ∧ last'+amount = last

private theorem Holds.read {b : SlotBank} {program mint key : Pubkey} (held : Holds b program mint key) :
    (openingAccount b key).data.size = 165 ∧
    balanceAt b.account program mint key = loadLE (openingAccount b key).data 64 8 := by
  obtain ⟨a, found, token⟩ := held
  simp only [openingAccount, found, Option.getD_some, balanceAt, Option.map_some, holding, token.mintOf,
    ite_true, readU64LE_toNat]
  exact ⟨token.length, True.intro⟩

private theorem issued_read {b : SlotBank} {program mint : Pubkey} {s : U64}
    (issued : issued? b.account program mint = some s) :
    (openingAccount b mint).data.size = 82 ∧ s.toNat = loadLE (openingAccount b mint).data 36 8 := by
  unfold issued? at issued
  obtain ⟨a, found, result⟩ := Option.bind_eq_some_iff.mp issued
  split at result
  · rename_i fields
    cases result
    rw [openingAccount, found]
    exact ⟨fields.2.1, readU64LE_toNat _ _⟩
  · contradiction

theorem inventory_effect {op : FundsInstruction} {b : SlotBank} {program mint left right : Pubkey}
    {keys : Array Pubkey} (inv : SupplyAccounted b.account program mint keys)
    (roles : Tracks b program mint left right op) :
    let pair := balanceOffsets op
    let l := loadLE (openingAccount b left).data pair.1 8
    let r := loadLE (openingAccount b right).data pair.2 8
    pair.1+8 ≤ (openingAccount b left).data.size ∧ pair.2+8 ≤ (openingAccount b right).data.size ∧
    ∀ l' r' n, BalanceEffect op (right = left) l r l' r' n → AccountedEffect op (right = left) l r l' r' n := by
  obtain ⟨s, issued, _⟩ := inv.issued
  obtain ⟨mintSize, supply⟩ := issued_read issued
  cases op <;> dsimp only [balanceOffsets, Tracks, BalanceEffect, AccountedEffect] at roles ⊢
  case transfer | transferChecked =>
    obtain ⟨first, last⟩ := roles
    obtain ⟨ls, lb⟩ := first.read
    obtain ⟨rs, rb⟩ := last.read
    refine ⟨by omega, by omega, fun _ _ _ ⟨funded, same, distinct⟩ => ⟨funded, same, fun ne => distinct ne ?_⟩⟩
    rw [← lb, ← rb]
    exact inv.pair_bound (Ne.symm ne)
  case mintTo | mintToChecked =>
    obtain ⟨rfl, last⟩ := roles
    obtain ⟨rs, rb⟩ := last.read
    refine ⟨by omega, by omega, fun _ _ _ effect => effect ?_⟩
    rw [← rb, ← supply]
    exact inv.balance_le_issued issued
  case burn | burnChecked =>
    obtain ⟨first, rfl⟩ := roles
    obtain ⟨ls, lb⟩ := first.read
    refine ⟨by omega, by omega, fun _ _ _ effect => effect ?_⟩
    rw [← lb, ← supply]
    exact inv.balance_le_issued issued

/-- A complete opening inventory is enough for all six bank effects. In
particular the caller supplies no pairwise overflow or holder/supply bound. -/
theorem committed_accounted {op : FundsInstruction} {b : SlotBank} {tx : Txn} {o : TxnOutcome} {a : Admitted}
    {ix : CompiledInstr} {program mint left right : Pubkey} {inventory : Array Pubkey}
    (ran : executeTxn b.toBank tx = o) (ok : o.error = none) (modeled : o.unmodelled = none)
    (admitted : admitTxn b.toBank tx = .ok a) (single : tx.instrs = #[ix])
    (inv : SupplyAccounted b.account program mint inventory) (roles : Tracks b program mint left right op) :
    let t := a.instructionContext tx o.feePayerLamports
    let env := a.executionEnv b.toBank t.accounts
    let instr := tx.instrInfo a.writable ix
    let i := slotAt instr 0
    let j := slotAt instr op.lastEndpoint
    let offsets := balanceOffsets op
    t.programKey? instr = some program → env.bpfTarget? (t.topLevelContext instr 0) instr = some (ready, false) →
    Call env (t.bpfTopLevel instr 0) instr op →
    a.keys[i]? = some left → a.keys[j]? = some right → a.writable[i]? = some true → a.writable[j]? = some true →
    ∃ (l r : Account), (b.commitAccounts tx.numSignatures o).account left = l.stored? ∧ (b.commitAccounts tx.numSignatures o).account right = r.stored? ∧
      AccountedEffect op (right = left) (loadLE (openingAccount b left).data offsets.1 8)
        (loadLE (openingAccount b right).data offsets.2 8)
        (loadLE l.data offsets.1 8) (loadLE r.data offsets.2 8) (loadLE ix.data 1 8) := by
  intro t env instr i j offsets prog selected call atL atR writeL writeR
  obtain ⟨fitsL, fitsR, exactEffect⟩ := inventory_effect inv roles
  obtain ⟨l, r, leftAt, rightAt, change⟩ :=
    committed_balances ran ok modeled admitted single prog selected call left right atL atR writeL writeR fitsL fitsR
  exact ⟨l, r, leftAt, rightAt, exactEffect _ _ _ change⟩

end Svm.Examples.PToken.Pinned
