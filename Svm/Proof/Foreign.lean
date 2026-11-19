import Svm.Proof.Access
import Svm.Proof.Lib.Array

/-!
# Accounts of programs a transaction does not name

What executing and committing a transaction can do to its accounts, joining
the statements about execution (`Svm/Proof/Keeps/Txn.lean`) with what
commit stores:

* `SlotBank.commit_foreign`: a funded account whose owner is not one of the
  transaction's keys keeps its data and owner and loses no lamports;
* `SlotBank.commit_changed`: an account that did change in one of those
  ways was, at some point of the execution, owned by the running program.
-/

namespace Svm

/-- A transaction that ran: its accounts after execution are those of
`runInstructions`, started on the transaction's keys and on accounts that
agree with the loaded ones except for the fee payer and the instructions
sysvar. -/
theorem executeAdmitted_after (bank : Bank) (tx : Txn) (a : Admitted)
    (hbase : a.base.stage = .rejected) :
    (executeAdmitted bank tx a).stage = .executed →
      ∃ (env : ExecEnv) (t0 : TxnCtx) (cu fuel : Nat),
        env.features = bank.features ∧ t0.keys = a.keys ∧
        (∀ i : Nat, i ≠ 0 → a.keys[i]! ≠ Pubkey.sysvarInstructions →
          t0.accounts[i]? = a.before[i]?) ∧
        (executeAdmitted bank tx a).after = (runInstructions env tx a.writable t0 cu 0 fuel).1.accounts := by
  unfold executeAdmitted
  simp only []
  repeat' split
  all_goals first
    | (intro hs; simp [hbase] at hs; done)
    | (intro _
       refine ⟨_, _, _, _, rfl, rfl, ?_, rfl⟩
       intro i hi hk
       simp [Admitted.instructionContext, Array.getElem?_mapIdx, hk, Array.set!_eq_setIfInBounds,
         Array.getElem?_setIfInBounds_ne (Ne.symm hi)])

namespace SlotBank

theorem put_get_self' (b : SlotBank) (k : Pubkey) (a : Account) :
    (b.put k a).get k = if a.lamports = 0 then emptyAccount else a := by
  by_cases h : a.lamports = 0 <;> simp [put, get, h]

/-- Committing a successful transaction: every writable account is what
execution left (or gone, if it holds no lamports), every other account
what it was. -/
theorem foldl_put_get (o : TxnOutcome)
    (hdup : ¬ ((List.range o.keys.size).any fun i =>
      (o.keys.extract (i + 1) o.keys.size).contains o.keys[i]!) = true)
    (hafter : o.after.size = o.keys.size) :
    ∀ (l : List Nat) (b : SlotBank), l.Nodup → (∀ i ∈ l, i < o.keys.size) →
      ∀ j, j < o.keys.size →
        ((l.foldl (commitStep o) b).get o.keys[j]!
          = if j ∈ l ∧ o.writable.getD j false = true then
              (if (o.after[j]!).lamports = 0 then emptyAccount else o.after[j]!)
            else b.get o.keys[j]!) := by
  intro l
  induction l with
  | nil => intro b _ _ j _; simp
  | cons a t ih =>
    intro b hnd hl j hj
    have hnd' := List.nodup_cons.mp hnd
    have ha : a < o.keys.size := hl a (List.mem_cons_self ..)
    have hka : o.keys[a]? = some o.keys[a]! := by simp [ha]
    have haa : o.after[a]? = some o.after[a]! := by simp [hafter, ha]
    rw [List.foldl_cons, ih _ hnd'.2 (fun i hi => hl i (List.mem_cons_of_mem _ hi)) j hj]
    by_cases hja : j = a
    · subst hja
      have hnot : ¬ j ∈ t := hnd'.1
      simp only [hnot, false_and, ite_false, List.mem_cons, true_or, true_and]
      unfold commitStep
      rw [hka, haa]
      cases hw : o.writable[j]? with
      | none => simp [hw, Array.getD_eq_getD_getElem?]
      | some w =>
        cases w with
        | true => simp [hw, Array.getD_eq_getD_getElem?, put_get_self']
        | false => simp [hw, Array.getD_eq_getD_getElem?]
    · have hne : o.keys[j]! ≠ o.keys[a]! := keys_ne o.keys hdup hja hj ha
      have hstep : ((commitStep o b a).get o.keys[j]!) = b.get o.keys[j]! := by
        unfold commitStep
        rw [hka, haa]
        split
        · rename_i k x hk _ _
          simp only [Option.some.injEq] at hk
          subst hk
          exact put_get_ne _ _ _ _ hne
        · rfl
      simp only [List.mem_cons, hja, false_or, hstep]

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
  · left; unfold commit; simp [hs]
  obtain ⟨_, hbefore, _, hdup, hbase⟩ := admitTxn_ok ha
  have hlt : i < a.keys.size := by
    rcases Nat.lt_or_ge i a.keys.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hk
  have hki : a.keys[i]! = k := getBang_of_getElem? hk
  have hshape : executeTxn b.toBank tx = { executeAdmitted b.toBank tx a with
      keys := a.keys, before := a.before
      nonce := if (executeAdmitted b.toBank tx a).stage = .rejected then none else a.nonce } := by
    generalize ho : executeTxn b.toBank tx = o at hs
    unfold executeTxn at ho
    simp only [ha] at ho
    split at ho
    · subst ho; simp at hs
    · exact ho.symm
  generalize ho : executeTxn b.toBank tx = o at hs hshape ⊢
  have hstage : o.stage = (executeAdmitted b.toBank tx a).stage := by rw [hshape]
  have herror : o.error = (executeAdmitted b.toBank tx a).error := by rw [hshape]
  have hkeys : o.keys = a.keys := by rw [hshape]
  have haft : o.after = (executeAdmitted b.toBank tx a).after := by rw [hshape]
  have hnon : ∀ n, o.nonce = some n → n.index ≠ i := by
    intro n hn
    rw [hshape] at hn
    simp only [] at hn
    split at hn
    · simp at hn
    · exact hnonce n hn
  by_cases hok : o.stage = .executed ∧ o.error = none
  · -- Succeeded: the account is what execution left, if it is writable.
    obtain ⟨hst, herr⟩ := hok
    have hst' : (executeAdmitted b.toBank tx a).stage = .executed := hstage ▸ hst
    obtain ⟨env, t0, cu, fuel, hfeat, ht0k, ht0a, hafter⟩ :=
      executeAdmitted_after b.toBank tx a (by rw [hbase]) hst'
    have hsz : o.after.size = o.keys.size := by
      rw [haft, executeAdmitted_after_size b.toBank tx a (by rw [hbase]) hst', hbefore, hkeys]
      simp
    have hget := foldl_put_get o (hkeys ▸ hdup) hsz (List.range o.keys.size) b List.nodup_range
      (fun j hj => List.mem_range.mp hj) i (hkeys ▸ hlt)
    have hacc : (b.commit tx o).get k = ((List.range o.keys.size).foldl (commitStep o) b).get k := by
      unfold get
      rw [commit_account_eq b tx o hs, commitAccounts_success_account b _ o hst herr]
    by_cases hw : i ∈ List.range o.keys.size ∧ o.writable.getD i false = true
    · right
      have hold : t0.accounts[i]? = some (b.get k) := by
        rw [ht0a i hi (hki ▸ hsys), hbefore, Array.getElem?_map, hk]
        rfl
      have hnew : (runInstructions env tx a.writable t0 cu 0 fuel).1.accounts[i]? = some o.after[i]! := by
        rw [← hafter, ← haft]
        have : i < o.after.size := by rw [hsz, hkeys]; exact hlt
        simp [this]
      refine ⟨env, t0, cu, fuel, o.after[i]!, hfeat, ht0k, hold, hnew, ?_⟩
      rw [hacc, ← hki, ← hkeys, hget]
      simp only [hw, and_self, ite_true]
    · left
      -- Not writable: nothing was stored for it.
      rw [commit_account_eq b tx o hs, commitAccounts_success_account b _ o hst herr]
      apply foldl_commitStep_account
      intro j hj hwj
      have hjlt : j < o.keys.size := by
        rcases Nat.lt_or_ge j o.keys.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none h] at hj
      have hji : j = i := by
        apply Classical.byContradiction
        intro hne
        have hjk : o.keys[j]! = k := getBang_of_getElem? hj
        rw [hkeys] at hjk hjlt
        exact keys_ne a.keys hdup hne hjlt hlt (hjk.trans hki.symm)
      subst hji
      apply hw
      refine ⟨List.mem_range.mpr hjlt, ?_⟩
      simp [Array.getD_eq_getD_getElem?, hwj]
  · -- Did not succeed: only the fee payer and the nonce account are stored.
    left
    rcases executeAdmitted_cases b.toBank tx a hbase with hrej | ⟨hnoop, _, _⟩ | ⟨l, _, _, _, _, hrest⟩
    · exact absurd (hstage ▸ hrej) hs
    · rw [commit_account_eq b tx o hs, commitAccounts_noop_account b _ o (hstage ▸ hnoop)]
    · rcases hrest with ⟨_, herr⟩ | ⟨hst, herr, _⟩
      · apply commit_failed_untouched b tx o k (herror ▸ herr)
        · rw [hkeys]
          intro h0
          exact keys_ne a.keys hdup hi hlt (by omega : 0 < a.keys.size)
            (hki.trans (getBang_of_getElem? h0).symm)
        · intro n hn
          rw [hkeys]
          intro hnk
          have hni := hnon n hn
          have hnlt : n.index < a.keys.size := by
            rcases Nat.lt_or_ge n.index a.keys.size with h | h
            · exact h
            · simp [Array.getElem?_eq_none h] at hnk
          exact keys_ne a.keys hdup hni hnlt hlt ((getBang_of_getElem? hnk).trans hki.symm)
      · exact absurd ⟨hstage ▸ hst, herror ▸ herr⟩ hok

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
      t0.keys = a.keys ∧ t0.accounts[i]? = some (b.get k) ∧ Steps t0 t' ∧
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
