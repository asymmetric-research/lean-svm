import Svm.Proof.TxnExecution
import Svm.Proof.Lib.Array

/-!
# Accounts of programs a transaction does not name

What executing and committing a transaction can do to its accounts, joining
the statements about execution (`Svm/Proof/Exec/Txn.lean`) with what
commit stores:

* `SlotBank.commit_foreign`: a funded account whose owner is not one of the
  transaction's keys keeps its data and owner and loses no lamports;
* `SlotBank.commit_changed`: an account that did change in one of those
  ways was, at some point of the execution, owned by the running program.
-/

namespace Svm

namespace SlotBank

/-- What committing a transaction does to one of its accounts (not the fee
payer, not the nonce account, not the instructions sysvar): nothing, or the
account is what execution returned for it (gone, if that holds no
lamports), where execution started from the account as the bank had it. -/
theorem commit_get_cases (b : SlotBank) (tx : Txn) (a : Admitted)
    (ha : admitTxn b.toBank tx = .ok a)
    (i : Nat) (k : Pubkey) (hk : a.keys[i]? = some k) (hi : i ≠ 0)
    (hnonce : ∀ n, a.nonce = some n → n.index ≠ i) (hsys : k ≠ Pubkey.sysvarInstructions) :
    (b.commit tx (executeTxn b.toBank tx)).account k = b.account k ∨
    ∃ (env : ExecEnv) (t0 : TxnCtx) (cu fuel : Nat) (new : Account),
      env.features = b.features ∧ t0.keys = a.keys ∧ t0.accounts[i]? = some (b.get k) ∧
      (runInstructions env tx a.writable t0 cu 0 fuel).1.accounts[i]? = some new ∧
      (b.commit tx (executeTxn b.toBank tx)).get k = if new.lamports = 0 then emptyAccount else new := by
  by_cases hs : (executeTxn b.toBank tx).stage = .rejected
  · left; rw [commit_rejected b tx hs]
  by_cases herr : (executeTxn b.toBank tx).error = none
  · -- Succeeded: the account is what execution left, if it is writable.
    obtain ⟨a', ha', suc⟩ := executeTxn_success rfl herr
    rw [ha] at ha'
    cases ha'
    have hat := commit_success_at b tx _ suc.executed herr (suc.keys ▸ admitted_keys_nodup ha)
      (show (executeTxn b.toBank tx).keys[i]? = some k by rw [suc.keys]; exact hk)
    unfold TxnOutcome.storedAt at hat
    cases haft : (executeTxn b.toBank tx).after[i]? with
    | none => left; simpa [haft] using hat
    | some x =>
      cases hw : (executeTxn b.toBank tx).writable[i]? with
      | none => left; simpa [haft, hw] using hat
      | some w =>
        cases w with
        | false => left; simpa [haft, hw] using hat
        | true =>
          right
          refine ⟨a.executionEnv b.toBank
              (a.instructionContext tx (executeTxn b.toBank tx).feePayerLamports).accounts,
            a.instructionContext tx (executeTxn b.toBank tx).feePayerLamports, a.budget.unitLimit,
            tx.instrs.size, x, rfl, rfl, ?_, ?_, ?_⟩
          · rw [Admitted.instructionContext_slot ha _ hk]
            simp only [hsys, hi, ite_false]
            rfl
          · have := suc.after
            rw [this] at haft
            exact haft
          · unfold get
            rw [hat]
            simp only [haft, hw, Account.stored?]
            split <;> rfl
  · -- Did not succeed: only the fee payer and the nonce account are stored.
    left
    obtain ⟨_, _, _, hdup, hbase⟩ := admitTxn_ok ha
    have hlt : i < a.keys.size := (Array.getElem?_eq_some_iff.mp hk).choose
    have hki : a.keys[i]! = k := getBang_of_getElem? hk
    have hshape := executeTxn_shape ha hs
    generalize executeTxn b.toBank tx = o at hs hshape herr ⊢
    have hstage : o.stage = (executeAdmitted b.toBank tx a).stage := by rw [hshape]
    have herror : o.error = (executeAdmitted b.toBank tx a).error := by rw [hshape]
    have hkeys : o.keys = a.keys := by rw [hshape]
    have hnon : ∀ n, o.nonce = some n → n.index ≠ i := by
      intro n hn
      rw [hshape] at hn
      simp only [] at hn
      split at hn
      · simp at hn
      · exact hnonce n hn
    rcases executeAdmitted_cases b.toBank tx a hbase with hrej | ⟨hnoop, _, _⟩ | ⟨l, _, _, _, _, hrest⟩
    · exact absurd (hstage ▸ hrej) hs
    · rw [commit_account_eq b tx o hs, commitAccounts_noop_account b _ o (hstage ▸ hnoop)]
    · rcases hrest with ⟨_, herr'⟩ | ⟨_, herr', _⟩
      · -- The account is at position `i` only: not the fee payer's, not the nonce's.
        have hnodup := admitted_keys_nodup ha
        apply commit_failed_untouched b tx o k (herror ▸ herr')
        · rw [hkeys]
          exact fun h0 => hi (getElem?_inj_of_nodup hnodup hk h0)
        · intro n hn
          rw [hkeys]
          exact fun hnk => hnon n hn (getElem?_inj_of_nodup hnodup hnk hk)
      · exact absurd (herror ▸ herr') herr

/-- **A transaction cannot touch the accounts of a program it does not
name.**  Execute and commit any transaction, whatever its programs do: an
account of the transaction that holds lamports and whose owner is not one
of the transaction's keys has the same data and owner afterwards, and no
fewer lamports.  (Accounts the transaction does not list are untouched
altogether, `commit_account`.)

Hypotheses: `virtual_address_space_adjustments` is not active (it is not on
mainnet); the account is not the fee payer (which pays the fee), not the
transaction's nonce account, and not the instructions sysvar. -/
theorem commit_foreign (b : SlotBank) (tx : Txn) (a : Admitted)
    (ha : admitTxn b.toBank tx = .ok a)
    (hv : b.features.active .virtual_address_space_adjustments = false)
    (i : Nat) (k : Pubkey) (hk : a.keys[i]? = some k) (hi : i ≠ 0)
    (hnonce : ∀ n, a.nonce = some n → n.index ≠ i)
    (hsys : k ≠ Pubkey.sysvarInstructions)
    (hpos : (b.get k).lamports ≠ 0) (hown : (b.get k).owner ∉ a.keys) :
    ((b.commit tx (executeTxn b.toBank tx)).get k).data = (b.get k).data ∧
    ((b.commit tx (executeTxn b.toBank tx)).get k).owner = (b.get k).owner ∧
    (b.get k).lamports ≤ ((b.commit tx (executeTxn b.toBank tx)).get k).lamports := by
  rcases commit_get_cases b tx a ha i k hk hi hnonce hsys with h | ⟨env, t0, cu, fuel, new, hf, hk0, hold, hnew, hget⟩
  · unfold get
    rw [h]
    exact ⟨rfl, rfl, Nat.le_refl _⟩
  · obtain ⟨_, _, hfor⟩ := runInstructions_foreign env (by rw [hf]; exact hv) tx a.writable t0 cu 0 fuel
    have hres := hfor i (b.get k) new hold hnew (by rw [hk0]; exact hown)
      (by rw [hk0, hk]; simpa using hsys)
    have hne : new.lamports ≠ 0 := fun h0 => hpos (Nat.le_zero.mp (h0 ▸ hres.2.2))
    rw [hget]
    simp only [hne, ite_false]
    exact hres

/-- **Only the owning program changes an account.**  Execute and commit
any transaction: if one of its funded accounts comes out with other data
or another owner, or with fewer lamports, then at some point of the
transaction's execution the account's owner was the running program.  The
point is a state `t'` reached from the state `t0` execution started in (in
which the account is as the bank had it) by stores the account rules
allow.

Hypotheses as for `commit_foreign`, without the one on the owner. -/
theorem commit_changed (b : SlotBank) (tx : Txn) (a : Admitted)
    (ha : admitTxn b.toBank tx = .ok a)
    (hv : b.features.active .virtual_address_space_adjustments = false)
    (i : Nat) (k : Pubkey) (hk : a.keys[i]? = some k) (hi : i ≠ 0)
    (hnonce : ∀ n, a.nonce = some n → n.index ≠ i)
    (hsys : k ≠ Pubkey.sysvarInstructions) (hpos : (b.get k).lamports ≠ 0)
    (hc : ((b.commit tx (executeTxn b.toBank tx)).get k).data ≠ (b.get k).data ∨
          ((b.commit tx (executeTxn b.toBank tx)).get k).owner ≠ (b.get k).owner ∨
          ((b.commit tx (executeTxn b.toBank tx)).get k).lamports < (b.get k).lamports) :
    ∃ (t0 t' : TxnCtx) (cur : Account),
      t0.keys = a.keys ∧ t0.accounts[i]? = some (b.get k) ∧ StoreSteps t0 t' ∧
      t'.accounts[i]? = some cur ∧ t'.running = some cur.owner := by
  rcases commit_get_cases b tx a ha i k hk hi hnonce hsys with h | ⟨env, t0, cu, fuel, new, hf, hk0, hold, hnew, hget⟩
  · exfalso
    unfold get at hc
    rw [h] at hc
    rcases hc with hc | hc | hc
    · exact hc rfl
    · exact hc rfl
    · exact Nat.lt_irrefl _ hc
  · have hst := runInstructions_steps env (by rw [hf]; exact hv) tx a.writable t0 cu 0 fuel
    -- What execution returned differs from what it started with in the same way.
    have hchg : new.data ≠ (b.get k).data ∨ new.owner ≠ (b.get k).owner ∨
        new.lamports < (b.get k).lamports := by
      rw [hget] at hc
      by_cases h0 : new.lamports = 0
      · exact Or.inr (Or.inr (by rw [h0]; exact Nat.pos_of_ne_zero hpos))
      · simpa only [h0, ite_false] using hc
    obtain ⟨t', cur, hs', hacc, hrun⟩ := hst.changed i (b.get k) new hold hnew hchg
      (by rw [hk0, hk]; simpa using hsys)
    exact ⟨t0, t', cur, hk0, hold, hs', hacc, hrun⟩

end SlotBank
end Svm
