import Svm.Proof.TxnExecution
import Svm.Proof.Rollback

/-! Project a successful instruction's frame to program-owned accounts in the
bank. Handle the system fee payer, reserved sysvar and zero-lamport deletion
where the runtime performs them. -/
namespace Svm

def Account.owned? (a : Account) (program : Pubkey) : Option Account :=
  if a.owner = program then some a else none

namespace SlotBank

theorem programAccounts_eq (b : SlotBank) (program key : Pubkey) :
    b.programAccounts program key = (b.account key).bind (·.owned? program) := rfl

theorem programAccounts_some {b : SlotBank} {program key : Pubkey} {account : Account} :
    b.programAccounts program key = some account ↔ b.account key = some account ∧ account.owner = program := by
  cases found : b.account key <;> simp [programAccounts_eq, found, Account.owned?]
  grind

/-- Stored bank accounts have positive lamports. This is the condition
maintained by `put` when a zero-lamport account is closed. -/
def Live (b : SlotBank) : Prop := ∀ k a, b.account k = some a → a.lamports ≠ 0

theorem Live.stored_get {b : SlotBank} (live : b.Live) (key : Pubkey) :
    ((b.account key).getD emptyAccount).stored? = b.account key := by
  cases found : b.account key with
  | none => rfl
  | some a => simp [Account.stored?, live key a found]

theorem Live.put {b : SlotBank} (live : b.Live) (key : Pubkey) (a : Account) : (b.put key a).Live := by
  intro k acc found
  by_cases same : k = key
  · subst k
    by_cases zero : a.lamports = 0 <;> simp_all [SlotBank.put]
  · exact live _ _ ((put_account_ne b _ _ _ same) ▸ found)

end SlotBank

namespace Admitted
variable {b : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome}

/-- Initial VM account at a bank-writable slot. A reserved sysvar can never
alias this slot. The fee payer can have a different lamport balance. -/
theorem writable_start (admitted : admitTxn b.toBank tx = .ok a)
    (fee : Nat) (instr : InstrInfo) (index : Nat) {i : Nat} {key : Pubkey}
    (slot : a.keys[i]? = some key) (write : a.writable[i]? = some true) :
    ((a.instructionContext tx fee).bpfTopLevel instr index).accounts[i]? = some
      (if i = 0 then {(b.account key).getD emptyAccount with lamports := fee} else (b.account key).getD emptyAccount) := by
  have other : key ≠ Pubkey.sysvarInstructions := by
    intro eq
    subst key
    have reserved := admitted_reserved admitted slot (by decide : Pubkey.sysvarInstructions ∈ reservedKeys)
    rw [write] at reserved
    contradiction
  have noMark : (a.instructionContext tx fee).keys[i]? ≠ some Pubkey.sysvarInstructions := by
    change a.keys[i]? ≠ _
    simp [slot, other]
  rw [TxnCtx.bpfTopLevel_other _ _ _ _ noMark, instructionContext_slot admitted fee slot, ite_eq_right other]
  rfl

/-- A non-system program's writable account reaches BPF execution with its
entire original value. This includes zero-token accounts. -/
theorem Successful.writable_owned (success : a.Successful b.toBank tx o) (admitted : admitTxn b.toBank tx = .ok a)
    (instr : InstrInfo) (index : Nat) {i : Nat} {key program : Pubkey} (nonSystem : program ≠ Pubkey.systemProgram)
    (slot : a.keys[i]? = some key) (write : a.writable[i]? = some true) :
    (((a.instructionContext tx o.feePayerLamports).bpfTopLevel instr index).accounts[i]?).bind (·.owned? program) =
      b.programAccounts program key := by
  rw [writable_start admitted _ _ _ slot write, SlotBank.programAccounts_eq]
  by_cases payer : i = 0
  · subst i
    have old : a.before[0]? = some ((b.account key).getD emptyAccount) := by
      rw [(admitTxn_ok admitted).2.1, Array.getElem?_map, slot, Option.map_some]; rfl
    have owner := validateFeePayer_owner success.paid
    rw [old] at owner
    cases found : b.account key <;> simp_all [Account.owned?, Ne.symm nonSystem]
  · cases found : b.account key <;> simp [payer, Account.owned?, emptyAccount, Ne.symm nonSystem]

/-- At a successful bank commit, a writable slot stores exactly the
post-execution account, including deletion at zero lamports. -/
theorem Successful.commit_writable (success : a.Successful b.toBank tx o) (admitted : admitTxn b.toBank tx = .ok a)
    (ok : o.error = none) {i : Nat} {key : Pubkey} {post : Account}
    (slot : a.keys[i]? = some key) (write : a.writable[i]? = some true) (after : o.after[i]? = some post) :
    (b.commit tx o).account key = post.stored? := by
  have bound := b.commit_success_at tx o success.executed ok (success.keys ▸ admitted_keys_nodup admitted)
    (success.keys ▸ slot)
  simpa only [TxnOutcome.storedAt, success.writable, write, after] using bound

/-- A slot untouched by the instruction preserves the program's complete
account at its bank key, regardless of writability or fee-payer aliasing. -/
theorem Successful.commit_unchanged (success : a.Successful b.toBank tx o) (admitted : admitTxn b.toBank tx = .ok a)
    (ok : o.error = none) (live : b.Live) (instr : InstrInfo) (index : Nat)
    {i : Nat} {key program : Pubkey} (nonSystem : program ≠ Pubkey.systemProgram) (slot : a.keys[i]? = some key)
    (unchanged : o.after[i]? = ((a.instructionContext tx o.feePayerLamports).bpfTopLevel instr index).accounts[i]?) :
    (b.commit tx o).programAccounts program key = b.programAccounts program key := by
  have stored := b.commit_success_at tx o success.executed ok (success.keys ▸ admitted_keys_nodup admitted)
    (success.keys ▸ slot)
  rw [SlotBank.programAccounts_eq, stored, TxnOutcome.storedAt, success.writable]
  by_cases write : a.writable[i]? = some true
  · rw [write, unchanged, writable_start admitted _ _ _ slot write]
    have start := success.writable_owned admitted instr index nonSystem slot write
    rw [writable_start admitted _ _ _ slot write] at start
    by_cases payer : i = 0
    · simp only [payer, ite_true, Option.bind_some] at start ⊢
      have owner := validateFeePayer_owner success.paid
      subst i
      have old : a.before[0]? = some ((b.account key).getD emptyAccount) := by
        rw [(admitTxn_ok admitted).2.1, Array.getElem?_map, slot, Option.map_some]; rfl
      rw [old] at owner
      change ((b.account key).getD emptyAccount).owner = Pubkey.systemProgram at owner
      by_cases depleted : o.feePayerLamports = 0 <;>
        simpa [Account.stored?, depleted, Account.owned?, owner, Ne.symm nonSystem] using start
    · simp only [ite_eq_right payer]
      rw [live.stored_get]
      rfl
  · cases after : o.after[i]? <;> cases w : a.writable[i]? <;> try rfl
    rename_i flag
    cases flag <;> first | rfl | contradiction

/-- Pointwise bank frame. The caller needs the instruction's frame only if
the transaction actually names the observed key. -/
theorem Successful.commit_unchanged_key (success : a.Successful b.toBank tx o) (admitted : admitTxn b.toBank tx = .ok a)
    (ok : o.error = none) (live : b.Live) (instr : InstrInfo) (index : Nat)
    {program : Pubkey} (nonSystem : program ≠ Pubkey.systemProgram) (key : Pubkey)
    (unchanged : ∀ i : Nat, a.keys[i]? = some key →
      o.after[i]? = ((a.instructionContext tx o.feePayerLamports).bpfTopLevel instr index).accounts[i]?) :
    (b.commit tx o).programAccounts program key = b.programAccounts program key := by
  by_cases member : key ∈ a.keys
  · obtain ⟨i, slot⟩ := Array.mem_iff_getElem?.mp member
    exact success.commit_unchanged admitted ok live instr index nonSystem slot (unchanged i slot)
  · have outside : key ∉ o.keys := success.keys ▸ member
    simp only [SlotBank.programAccounts_eq, SlotBank.commit_account _ _ _ _ outside]

/-- A program that returns the loader's complete original account table
preserves every non-system program's bank view, including zero-token
account holders and keys outside the transaction. -/
theorem Successful.commit_unchanged_program (success : a.Successful b.toBank tx o) (admitted : admitTxn b.toBank tx = .ok a)
    (ok : o.error = none) (live : b.Live) (instr : InstrInfo) (index : Nat)
    (unchanged : o.after = ((a.instructionContext tx o.feePayerLamports).bpfTopLevel instr index).accounts)
    (program : Pubkey) (nonSystem : program ≠ Pubkey.systemProgram) :
    (b.commit tx o).programAccounts program = b.programAccounts program := by
  funext key
  exact success.commit_unchanged_key admitted ok live instr index nonSystem key (fun _ _ => unchanged ▸ rfl)

/-- Connect a specific resolved writable argument back to its original,
program-owned bank account. -/
structure OwnedSlot (a : Admitted) (b : SlotBank) (program : Pubkey) (i : Nat) (key : Pubkey) (account : Account) : Prop where
  named : a.keys[i]? = some key
  writable : a.writable[i]? = some true
  original : b.programAccounts program key = some account

theorem Successful.owned_slot (success : a.Successful b.toBank tx o) (admitted : admitTxn b.toBank tx = .ok a)
    {program : Pubkey} (nonSystem : program ≠ Pubkey.systemProgram) (ix : CompiledInstr) (index : Nat)
    (arg : ResolvedAccount ((a.instructionContext tx o.feePayerLamports).bpfTopLevel (tx.instrInfo a.writable ix) index))
    (member : arg.arg ∈ (tx.instrInfo a.writable ix).accounts)
    (write : arg.arg.isWritable = true) (owner : arg.account.owner = program) :
    a.OwnedSlot b program arg.arg.indexInTxn arg.key arg.account := by
  have named : a.keys[arg.arg.indexInTxn]? = some arg.key := by
    simpa only [TxnCtx.bpfTopLevel_keys, instructionContext] using arg.keyAt
  have flag := (tx.instrInfo_writable a.writable ix member).symm.trans write
  rw [Array.getD_eq_getD_getElem?] at flag
  have writable : a.writable[arg.arg.indexInTxn]? = some true := by
    cases h : a.writable[arg.arg.indexInTxn]? <;> simp_all
  have old := success.writable_owned admitted (tx.instrInfo a.writable ix) index nonSystem named writable
  rw [arg.accountAt, Option.bind_some] at old
  exact ⟨named, writable, old.symm.trans (by simp [Account.owned?, owner])⟩

theorem OwnedSlot.commit_data {program key : Pubkey} {i : Nat} {account : Account}
    (slot : a.OwnedSlot b program i key account) (success : a.Successful b.toBank tx o)
    (admitted : admitTxn b.toBank tx = .ok a) (ok : o.error = none) (live : b.Live) (data : ByteArray)
    (post : o.after[i]? = some {account with data}) : (b.commit tx o).programAccounts program key = some {account with data} := by
  obtain ⟨original, owner⟩ := SlotBank.programAccounts_some.mp slot.original
  refine SlotBank.programAccounts_some.mpr ⟨?_, owner⟩
  rw [success.commit_writable admitted ok slot.named slot.writable post]
  simp [Account.stored?, live _ _ original]

end Admitted
end Svm
