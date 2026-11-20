import Svm.Proof.ProgramAccounts
import Svm.Proof.ByteFrame

/-! Follow a program's accounts between top-level instructions. Writable
slots use the current transaction table. For read-only and unloaded keys,
the bank remains authoritative. Admission makes the slot for a key unique
even when several instruction arguments name it. -/
namespace Svm

/-- A bank key keeps its existence, lamports, owner and executable flag.
Only the allowed bytes of its account data can have changed. -/
inductive AccountDataFrame (writes : Nat → Prop) : Option Account → Option Account → Prop where
  | absent : AccountDataFrame writes none none
  | stored {a : Account} {data : ByteArray} : ByteFrame a.data data writes →
      AccountDataFrame writes (some a) (some {a with data})

namespace AccountDataFrame
variable {writes : Nat → Prop} {a b c : Option Account}

theorem refl (a : Option Account) (writes : Nat → Prop) : AccountDataFrame writes a a := by
  cases a with
  | none => exact .absent
  | some a => exact .stored (ByteFrame.refl a.data writes)

theorem trans (first : AccountDataFrame writes a b) (second : AccountDataFrame writes b c) :
    AccountDataFrame writes a c := by
  cases first with
  | absent => exact second
  | stored f => cases second with | stored g => exact .stored (f.trans g)

theorem lamports (h : AccountDataFrame writes a b) : b.map Account.lamports = a.map Account.lamports := by
  cases h <;> rfl

end AccountDataFrame

/-- Every account visible in this lookup has a positive lamport balance. -/
def AccountTable.Live (lookup : Pubkey → Option Account) : Prop :=
  ∀ key acc, lookup key = some acc → acc.lamports ≠ 0

theorem SlotBank.Live.programAccounts {b : SlotBank} (live : b.Live) (program : Pubkey) :
    AccountTable.Live (b.programAccounts program) :=
  fun key acc found => live key acc (SlotBank.programAccounts_some.mp found).1

namespace Admitted

/-- View during execution, before commit deletes zero-lamport accounts.
A missing slot has the same fallback as transaction writeback. -/
def programView (a : Admitted) (b : SlotBank) (program : Pubkey) (accounts : Array Account)
    (key : Pubkey) : Option Account :=
  let i := a.keys.toList.idxOf key
  if key ∈ a.keys ∧ a.writable[i]? = some true then
    match accounts[i]? with
    | some acc => acc.owned? program
    | none => b.programAccounts program key
  else b.programAccounts program key

variable {b : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome}

theorem programView_at (unique : a.keys.toList.Nodup) {i : Nat} {key : Pubkey}
    (slot : a.keys[i]? = some key) (b : SlotBank) (program : Pubkey) (accounts : Array Account) :
    a.programView b program accounts key =
      if a.writable[i]? = some true then
        match accounts[i]? with
        | some acc => acc.owned? program
        | none => b.programAccounts program key
      else b.programAccounts program key := by
  obtain ⟨room, found⟩ := Array.getElem?_eq_some_iff.mp slot
  have index := unique.idxOf_getElem i room
  simp only [Array.getElem_toList, found] at index
  simp only [programView, Array.mem_iff_getElem?.mpr ⟨i, slot⟩, index, true_and]

/-- Only the writable slot of the observed key can affect its program view. -/
theorem programView_congr_at (unique : a.keys.toList.Nodup) (b : SlotBank) (program key : Pubkey)
    {before after : Array Account}
    (agree : ∀ i : Nat, a.keys[i]? = some key → a.writable[i]? = some true → after[i]? = before[i]?) :
    a.programView b program after key = a.programView b program before key := by
  by_cases listed : key ∈ a.keys
  · obtain ⟨i, slot⟩ := Array.mem_iff_getElem?.mp listed
    rw [programView_at unique slot, programView_at unique slot]
    split
    · rename_i write
      rw [agree i slot write]
    · rfl
  · simp [programView, listed]

/-- The runtime can mark its instructions sysvar at each invocation without
changing the bank-visible program view. -/
theorem programView_mark (admitted : admitTxn b.toBank tx = .ok a) {t : TxnCtx} (keys : t.keys = a.keys)
    (instr : InstrInfo) (index : Nat) (program : Pubkey) :
    a.programView b program (t.bpfTopLevel instr index).accounts = a.programView b program t.accounts := by
  funext key
  exact programView_congr_at (admitted_keys_nodup admitted) b program key
    (fun _ slot write => writable_mark admitted keys instr index slot write)

/-- Read a program-owned value from a writable slot in any intermediate table. -/
theorem WritableSlot.programView {i : Nat} {key program : Pubkey} (slot : a.WritableSlot i key)
    (unique : a.keys.toList.Nodup) {accounts : Array Account} {acc : Account}
    (found : accounts[i]? = some acc) (owned : acc.owner = program) :
    a.programView b program accounts key = some acc := by
  simp [programView_at unique slot.named, slot.writable, found, Account.owned?, owned]

theorem Successful.initialView (success : a.Successful b.toBank tx o) (admitted : admitTxn b.toBank tx = .ok a)
    {program : Pubkey} (nonSystem : program ≠ Pubkey.systemProgram) :
    a.programView b program (a.instructionContext tx o.feePayerLamports).accounts = b.programAccounts program := by
  funext key
  by_cases listed : key ∈ a.keys
  · obtain ⟨i, slot⟩ := Array.mem_iff_getElem?.mp listed
    rw [programView_at (admitted_keys_nodup admitted) slot]
    split
    · rename_i write
      have old := success.initial_owned admitted nonSystem slot write
      cases h : (a.instructionContext tx o.feePayerLamports).accounts[i]? with
      | none => rfl
      | some acc => simpa only [h, Option.bind_some] using old
    · rfl
  · simp [programView, listed]

/-- On successful commit, a program view containing only funded accounts
agrees with storage at every address. Zero-lamport writes owned by other
programs can still be deleted. -/
theorem Successful.commitView (success : a.Successful b.toBank tx o) (admitted : admitTxn b.toBank tx = .ok a)
    (ok : o.error = none) {program : Pubkey} (live : AccountTable.Live (a.programView b program o.after)) :
    (b.commitAccounts tx.numSignatures o).programAccounts program = a.programView b program o.after := by
  funext key
  by_cases listed : key ∈ a.keys
  · obtain ⟨i, slot⟩ := Array.mem_iff_getElem?.mp listed
    have unique := admitted_keys_nodup admitted
    have stored := b.commit_success_at tx o success.executed ok (success.keys ▸ unique) (success.keys ▸ slot)
    rw [programView_at unique slot, SlotBank.programAccounts_eq, stored]
    simp only [TxnOutcome.storedAt, success.writable]
    cases hw : a.writable[i]? with
    | none => cases o.after[i]? <;> rfl
    | some flag =>
      cases flag with
      | false => cases o.after[i]? <;> rfl
      | true =>
        cases post : o.after[i]? with
        | none => rfl
        | some acc =>
          by_cases owner : acc.owner = program
          · have present : a.programView b program o.after key = some acc := by
              simp [programView_at unique slot, hw, post, Account.owned?, owner]
            simp [Account.stored?, live key acc present, Account.owned?, owner]
          · by_cases zero : acc.lamports = 0 <;> simp [Account.stored?, zero, Account.owned?, owner]
  · have outside : key ∉ o.keys := success.keys ▸ listed
    simp only [programView, listed, false_and, ite_false, SlotBank.programAccounts_eq,
      SlotBank.commitAccounts_account _ _ _ _ outside]

end Admitted
end Svm
