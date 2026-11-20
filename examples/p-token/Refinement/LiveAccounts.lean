import Refinement.Inventory

/-! The six balance changes observed in live bank accounts. For ordinary
transfers the binary reads the native flag before moving any lamports.
Minting and burning always preserve the lamport words. -/
set_option autoImplicit false
namespace Svm.Examples.PToken.Pinned
open Svm.VMRefinement
open ProofVM.Examples.PToken.Any (FundsInstruction)
open Ledger

/-- The option byte at token-account data offset 109 is clear for a regular
transfer. Minting and burning need no premise on this byte. -/
def Ordinary (op : FundsInstruction) (source : Account) : Prop :=
  match op with
  | .transfer | .transferChecked => loadLE source.data 109 1 = 0
  | _ => True

private theorem ordinary_input {op : FundsInstruction} {b after : SlotBank} {mint program left right : Pubkey}
    {buf out : ByteArray} {now : Account} (roles : Tracks b program mint left right op)
    (first : StoredArgument b after left buf out (ProofVM.Abi.account buf 0) now)
    (ordinary : Ordinary op (openingAccount b left)) : op.dataOnly buf := by
  cases op with
  | transfer | transferChecked =>
    obtain ⟨a, found, token⟩ := roles.1
    have size : (openingAccount b left).data.size = 165 := by simpa [openingAccount, found] using token.length
    have byte := first.openingData 109 1 (by omega)
    apply BitVec.eq_of_toNat_eq
    change (ProofVM.fieldAt buf (ProofVM.Abi.account buf 0+197) 1).toNat = 0
    rw [show ∀ p : Nat, p+197 = p+88+109 from fun _ => by omega, byte, fieldNat (by decide)]
    exact ordinary
  | mintTo | mintToChecked | burn | burnChecked => trivial

private theorem opening_records {op : FundsInstruction} {b : SlotBank} {program mint left right : Pubkey}
    {keys : Array Pubkey} (inv : SupplyAccounted b.account program mint keys)
    (roles : Tracks b program mint left right op) :
    (b.account left = some (openingAccount b left) ∧ (openingAccount b left).owner = program) ∧
    (b.account right = some (openingAccount b right) ∧ (openingAccount b right).owner = program) := by
  have known {k : Pubkey} (h : Holds b program mint k) :
      b.account k = some (openingAccount b k) ∧ (openingAccount b k).owner = program := by
    obtain ⟨acc, found, token⟩ := h
    rw [openingAccount, found]
    exact ⟨rfl, token.owned⟩
  have minted : b.account mint = some (openingAccount b mint) ∧ (openingAccount b mint).owner = program := by
    obtain ⟨s, issued, _⟩ := inv.issued
    unfold issued? at issued
    obtain ⟨acc, found, state⟩ := Option.bind_eq_some_iff.mp issued
    rw [openingAccount, found]
    split at state
    · exact ⟨rfl, (by assumption : acc.owner = program ∧ _).1⟩
    · contradiction
  cases op with
  | transfer | transferChecked => exact ⟨known roles.1, known roles.2⟩
  | mintTo | mintToChecked => exact ⟨roles.1 ▸ minted, known roles.2⟩
  | burn | burnChecked => exact ⟨known roles.1, roles.2 ▸ minted⟩

/-- Exact debit, credit and issuance at two accounts which still exist in
the committed bank. The input assumptions describe the opening bank and
transaction. Ordinary transfers, minting and burning preserve both accounts'
full lamport balances. -/
theorem committed_live {op : FundsInstruction} {b : SlotBank} {tx : Txn} {o : TxnOutcome} {a : Admitted}
    {ix : CompiledInstr} {program mint left right : Pubkey} {inventory : Array Pubkey}
    (ran : executeTxn b.toBank tx = o) (ok : o.error = none) (modeled : o.unmodelled = none)
    (admitted : admitTxn b.toBank tx = .ok a) (single : tx.instrs = #[ix])
    (live : b.Live) (words : ∀ k acc, b.account k = some acc → acc.lamports < 2^64)
    (nonSystem : program ≠ Pubkey.systemProgram) (inv : SupplyAccounted b.account program mint inventory)
    (roles : Tracks b program mint left right op) (ordinary : Ordinary op (openingAccount b left)) :
    let t := a.instructionContext tx o.feePayerLamports
    let env := a.executionEnv b.toBank t.accounts
    let instr := tx.instrInfo a.writable ix
    let i := slotAt instr 0
    let j := slotAt instr op.lastEndpoint
    let offsets := balanceOffsets op
    t.programKey? instr = some program → env.bpfTarget? (t.topLevelContext instr 0) instr = some (ready, false) →
    Call env (t.bpfTopLevel instr 0) instr op →
    a.keys[i]? = some left → a.keys[j]? = some right → a.writable[i]? = some true → a.writable[j]? = some true →
    ∃ (l r : Account), (b.commitAccounts tx.numSignatures o).account left = some l ∧ (b.commitAccounts tx.numSignatures o).account right = some r ∧
      l.lamports = (openingAccount b left).lamports ∧ r.lamports = (openingAccount b right).lamports ∧
      AccountedEffect op (right = left) (loadLE (openingAccount b left).data offsets.1 8)
        (loadLE (openingAccount b right).data offsets.2 8)
        (loadLE l.data offsets.1 8) (loadLE r.data offsets.2 8) (loadLE ix.data 1 8) := by
  intro t env instr i j offsets prog selected call atL atR writeL writeR
  obtain ⟨actual, hadmit, success⟩ := executeTxn_success ran ok
  obtain rfl := Except.ok.inj (hadmit.symm.trans admitted)
  have notPayer {k : Pubkey} {slot : Nat} (atK : actual.keys[slot]? = some k)
      (own : (openingAccount b k).owner = program) : slot ≠ 0 := by
    rintro rfl
    have paid := validateFeePayer_owner success.paid
    rw [(admitTxn_facts admitted).account atK] at paid
    exact nonSystem (own.symm.trans paid)
  obtain ⟨⟨foundL, ownerL⟩, foundR, ownerR⟩ := opening_records inv roles
  obtain ⟨sr, last, _, _, layout, effects, _, bounded, args⟩ := committed ran ok modeled admitted single prog selected call
  rw [← effects.output] at args
  have hi : op.lastEndpoint < instr.accounts.size := layout.count ▸ effects.endpoints
  have h0 : 0 < instr.accounts.size := by omega
  obtain ⟨l, ls, coinL, _⟩ := stored_argument admitted layout effects call.accounts bounded 0 h0 (args _ h0) left atL writeL
  obtain ⟨r, rs, coinR, _⟩ := stored_argument admitted layout effects call.accounts bounded _ hi (args _ hi) right atR writeR
  have plain := ordinary_input roles ls ordinary
  have lvalue := coinL plain
  have rvalue := coinR plain
  rw [ite_eq_right (notPayer atL ownerL), Nat.mod_eq_of_lt (words _ _ foundL)] at lvalue
  rw [ite_eq_right (notPayer atR ownerR), Nat.mod_eq_of_lt (words _ _ foundR)] at rvalue
  have lpos := live _ _ foundL
  have rpos := live _ _ foundR
  refine ⟨l, r, by simpa [Account.stored?, lvalue, lpos] using ls.stored,
    by simpa [Account.stored?, rvalue, rpos] using rs.stored, lvalue, rvalue, ?_⟩
  have same := slots_eq_iff_values_eq (admitTxn_facts admitted).nodup atR atL
  obtain ⟨roomL, roomR, exactChange⟩ := inventory_effect inv roles
  have change := bank_balances layout bounded effects ls rs same roomL roomR
  rw [fieldNat (by decide : 8 ≤ 8)] at change
  exact exactChange _ _ _ change

end Svm.Examples.PToken.Pinned
