import Svm.Proof.Nonce

/-! Account ownership at the fee and nonce boundaries. On failure the bank
can charge a system account or advance its durable nonce. Program-owned
accounts are observed at their real bank keys. -/
namespace Svm

theorem storedNonce_owner {a : Account} {authority : Pubkey} {hash : ByteArray}
    (ok : storedNonce a = some (authority, hash)) : a.owner = Pubkey.systemProgram := by
  apply Classical.byContradiction
  intro foreign
  simp [storedNonce, foreign] at ok

private theorem validateFeePayer_foreign (bank : Bank) (rent : RentSysvar) (fee : Nat) (payer : Account)
    (foreign : payer.owner ≠ Pubkey.systemProgram) :
    validateFeePayer bank rent payer fee = .error .invalidAccountForFee := by
  by_cases empty : payer.lamports = 0 <;>
    simp [validateFeePayer, empty, foreign]

theorem validateFeePayer_owner {bank : Bank} {rent : RentSysvar} {fee left : Nat} {payer : Account}
    (paid : validateFeePayer bank rent payer fee = .ok left) : payer.owner = Pubkey.systemProgram := by
  apply Classical.byContradiction
  intro foreign
  rw [validateFeePayer_foreign bank rent fee payer foreign] at paid
  contradiction

private theorem admitTxn_base_stage {bank : Bank} {tx : Txn} {a : Admitted}
    (ok : admitTxn bank tx = .ok a) : a.base.stage = .rejected := by
  rw [(admitTxn_facts ok).base]

/-- Reaching either charged stage implies a system-owned fee payer. -/
theorem executeAdmitted_payer_owner {bank : Bank} {tx : Txn} {a : Admitted}
    (admitted : admitTxn bank tx = .ok a)
    {r} (run : executeAdmitted bank tx a = .ok r) (charged : r.stage = .feesOnly ∨ r.stage = .executed) :
    (a.before[0]?.getD emptyAccount).owner = Pubkey.systemProgram := by
  apply Classical.byContradiction
  intro foreign
  have bad (fee : Nat) := validateFeePayer_foreign bank a.rent fee _ foreign
  have base := admitTxn_base_stage admitted
  cases a with
  | mk rent keys writable before budget initial nonce =>
    simp only [] at base bad
    cases hw : tx.isWritableInMessage 0 <;>
      cases relax : bank.features.active .relax_fee_payer_constraint && nonce.isNone <;>
      simp [executeAdmitted, hw, bad, relax] at run <;> subst r <;> simp_all

/-- The pre-execution account table and the two permitted rollback owners,
as established by transaction admission and fee payment. -/
structure TxnOutcome.ChargedAccounts (bank : Bank) (o : TxnOutcome) : Prop where
  before : o.before = o.keys.map (fun k => (bank.account k).getD emptyAccount)
  payerOwner : ∀ a, o.before[0]? = some a → a.owner = Pubkey.systemProgram
  nonceOwner : ∀ n a, o.nonce = some n → o.before[n.index]? = some a → a.owner = Pubkey.systemProgram

theorem executeTxn_charged_accounts {bank : Bank} {tx : Txn} {o : TxnOutcome} (run : executeTxn bank tx = .ok o)
    (charged : o.stage = .feesOnly ∨ o.stage = .executed) : o.ChargedAccounts bank := by
  have hs : o.stage ≠ .rejected := by rcases charged with h | h <;> simp [h]
  obtain ⟨a, inc⟩ := executeTxn_admitted run hs
  refine ⟨by rw [inc.before, inc.keys, inc.facts.before], ?_, ?_⟩
  · intro payer slot
    rw [inc.before] at slot
    have owner := executeAdmitted_payer_owner inc.admitted inc.run (inc.stage ▸ charged)
    simpa [slot] using owner
  · intro n account nonce slot
    rw [inc.nonce] at nonce
    rw [inc.before] at slot
    obtain ⟨old, _, found, stored, _⟩ := nonceUse_some (inc.facts.nonceUse_eq nonce)
    exact Option.some.inj (slot.symm.trans found) ▸ storedNonce_owner stored

namespace SlotBank

/-- Lookup restricted to one owning program. Equality of these functions
preserves existence, lamports, metadata and all data bytes at every key. -/
def programAccounts (b : SlotBank) (program key : Pubkey) : Option Account := do
  let acc ← b.account key
  if acc.owner = program then some acc else none

theorem commit_ok_programAccounts {b next : SlotBank} {tx : Txn} {o : TxnOutcome}
    (hc : b.commit tx o = .ok next) (program : Pubkey) :
    next.programAccounts program = (b.commitAccounts tx.numSignatures o).programAccounts program := by
  funext key
  simp only [programAccounts, commit_ok_accounts hc]

private theorem programAccounts_none {b : SlotBank} {key program : Pubkey}
    (foreign : ((b.account key).getD emptyAccount).owner ≠ program) :
    b.programAccounts program key = none := by
  cases hk : b.account key <;> simp_all [programAccounts]

private theorem put_foreign {b : SlotBank} {program key : Pubkey} {a : Account}
    (original : b.programAccounts program key = none) (foreign : a.owner ≠ program) :
    (b.put key a).programAccounts program = b.programAccounts program := by
  funext k
  by_cases atKey : k = key
  · subst k
    rw [original]
    by_cases zero : a.lamports = 0 <;> simp [programAccounts, account_put, Account.stored?, zero, foreign]
  · simp only [programAccounts, put_account_ne b key k a atKey]

/-- The rollback writes only at the payer and nonce slots. Prove both
slots have a different owner, then every account of the program is retained.
This composition also covers a nonce account that pays its own fee. -/
theorem commitAccounts_failed_program {b : SlotBank} {o : TxnOutcome} (numSignatures : Nat) (program : Pubkey)
    (failed : o.error.isNone = false)
    (before : o.before = o.keys.map (fun k => (b.account k).getD emptyAccount))
    (payer : ∀ a, o.before[0]? = some a → a.owner ≠ program)
    (nonce : ∀ n a, o.nonce = some n → o.before[n.index]? = some a → a.owner ≠ program) :
    (b.commitAccounts numSignatures o).programAccounts program = b.programAccounts program := by
  have write (b' : SlotBank) (unchanged : b'.programAccounts program = b.programAccounts program)
      (i : Nat) (k : Pubkey) (old new : Account) (key : o.keys[i]? = some k)
      (slot : o.before[i]? = some old) (foreign : old.owner ≠ program) (owner : new.owner = old.owner) :
      (b'.put k new).programAccounts program = b.programAccounts program := by
    rw [before, Array.getElem?_map, key, Option.map_some, Option.some.injEq] at slot
    have absent := programAccounts_none (b := b) (key := k) (program := program) (slot ▸ foreign)
    exact (put_foreign (unchanged ▸ absent) (owner ▸ foreign)).trans unchanged
  let afterNonce := match o.nonce with
    | some n =>
      match o.keys[n.index]?, o.before[n.index]? with
      | some k, some a =>
        b.put k {a with data := n.advancedData, lamports := if n.index = 0 then o.feePayerLamports else a.lamports}
      | _, _ => b
    | none => b
  have nonceStep : afterNonce.programAccounts program = b.programAccounts program := by
    unfold afterNonce
    split
    · rename_i n hn
      split
      · rename_i k a hk ha
        exact write b rfl n.index k a _ hk ha (nonce n a hn ha) rfl
      · rfl
    · rfl
  have rollback :
      (if (o.nonce.map (·.index)) = some 0 then afterNonce
       else match o.keys[0]?, o.before[0]? with
            | some k, some a => afterNonce.put k {a with lamports := o.feePayerLamports}
            | _, _ => afterNonce).programAccounts program = b.programAccounts program := by
    split
    · exact nonceStep
    · split
      · rename_i k a hk ha
        exact write afterNonce nonceStep 0 k a _ hk ha (payer a ha) rfl
      · exact nonceStep
  unfold commitAccounts
  cases o.stage <;> simp only [failed, Bool.false_eq_true, ite_false] <;> first | rfl | exact rollback

/-- A failed transaction preserves the entire bank view of any non-system
program, at every address. This includes the fee payer and durable nonce,
and applies to failures during any instruction or after instruction execution. -/
theorem failed_txn_preserves_program (b : SlotBank) (tx : Txn) (program : Pubkey)
    {o : TxnOutcome} (ran : executeTxn b.toBank tx = .ok o) (nonSystem : program ≠ Pubkey.systemProgram) (failed : o.error.isNone = false) :
    (b.commitAccounts tx.numSignatures o).programAccounts program = b.programAccounts program := by
  change (b.commitAccounts tx.numSignatures o).programAccounts program = _
  by_cases rejected : o.stage = .rejected
  · simp [commitAccounts, rejected]
  by_cases noop : o.stage = .noop
  · unfold commitAccounts
    rw [noop]
    rfl
  have charged : o.stage = .feesOnly ∨ o.stage = .executed := by
    cases hs : o.stage <;> simp_all
  have facts := executeTxn_charged_accounts (bank := b.toBank) (tx := tx) (o := o) ran charged
  exact commitAccounts_failed_program tx.numSignatures program failed facts.before
    (fun a slot => (facts.payerOwner a slot) ▸ nonSystem.symm)
    (fun n a hn slot => (facts.nonceOwner n a hn slot) ▸ nonSystem.symm)

end SlotBank
end Svm
