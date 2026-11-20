import Svm.Proof.Exec.Executor
import Svm.Spec.Txn.Execute

/-!
# A transaction's instructions keep account-table properties

In particular execution returns as many accounts as the transaction
loaded.
-/

namespace Svm
variable {G : TxnCtx → Prop}

/-- The instructions of a transaction keep `G` and leave the instruction
stack as they found it. -/
theorem runInstructions_keeps (env : ExecEnv) (hG : AccountInv (SystemWrite (System.durableNonce env.lastBlockhash.1)) G)
    (hm : MemSafe G env.features) (tx : Txn)
    (writable : Array Bool) (S : List InstrFrame) :
    ∀ (fuel : Nat) (t : TxnCtx) (cu i : Nat), Framed G S t →
      Framed G S (runInstructions env tx writable t cu i fuel).txn := by
  intro fuel
  induction fuel with
  | zero => intro t cu i h; unfold runInstructions; exact h
  | succ n ih =>
    intro t cu i h
    unfold runInstructions
    split
    · exact h
    · have ho := fun instr => executeTopLevel_keeps env hG hm S t instr cu i h
      simp only []
      split
      · exact ho _
      · exact ho _
      · exact ih _ _ _ (ho _)

/-- "The account table has `n` entries" survives storing any account. -/
theorem size_anyStore (n : Nat) : AnyStore (fun t => t.accounts.size = n) := by
  intro t idx a h; simpa [TxnCtx.setAccount] using h

theorem size_inv (W : StoreRule) (n : Nat) : AccountInv W (fun t => t.accounts.size = n) where
  store := fun t idx a _ _ h => size_anyStore n t idx a h
  frame := by intro t t' he _ h; rw [he]; exact h

/-- Execution returns as many accounts as it was given. -/
theorem runInstructions_size (env : ExecEnv) (tx : Txn) (writable : Array Bool) (t : TxnCtx)
    (cu i fuel : Nat) : (runInstructions env tx writable t cu i fuel).txn.accounts.size = t.accounts.size :=
  (runInstructions_keeps env (size_inv _ t.accounts.size) (Or.inr (size_anyStore _)) tx writable t.stack
    fuel t cu i ⟨rfl, rfl⟩).1

/-- A transaction that ran has as many accounts after as before. -/
theorem executeAdmitted_after_size (bank : Bank) (tx : Txn) (a : Admitted)
    (hbase : a.base.stage = .rejected) :
    ∀ {o}, executeAdmitted bank tx a = .ok o → o.stage = .executed → o.after.size = a.before.size := by
  intro o run
  unfold executeAdmitted at run
  simp only [] at run
  repeat' split at run
  all_goals cases run
  all_goals first
    | (intro hs; simp [hbase] at hs; done)
    | (intro _; simp [runInstructions_size, Admitted.instructionContext])

/-! ## Who may change an account -/

/-- `t` is reached from `t0` by stores the account rules allow and by
changes that leave the accounts and the keys alone. -/
inductive StoreSteps (t0 : TxnCtx) : TxnCtx → Prop
  | refl : StoreSteps t0 t0
  | store {t : TxnCtx} (idx : Nat) (a : Account) : StoreSteps t0 t → AllowedStore t idx a → StoreSteps t0 (t.setAccount idx a)
  | frame {t t' : TxnCtx} : StoreSteps t0 t → t'.accounts = t.accounts → t'.keys = t.keys → StoreSteps t0 t'

theorem storeSteps_inv (W : StoreRule) (t0 : TxnCtx) : AccountInv W (StoreSteps t0) where
  store := fun _ idx a hj _ h => .store idx a h hj
  frame := fun _ _ ha hk h => .frame h ha hk

/-- **Only the owning program changes an account.**  Whatever programs a
transaction runs, with every syscall and nested invocation, its execution
is a sequence of account stores each of which either leaves the account's
data and owner alone and takes no lamports from it, or is made when the
account's owner is the running program (the program of the instruction on
top of the instruction stack), or writes the instructions sysvar.
Assumes that `virtual_address_space_adjustments` is not active. -/
theorem runInstructions_steps (env : ExecEnv)
    (hv : env.features.active .virtual_address_space_adjustments = false) (tx : Txn)
    (writable : Array Bool) (t : TxnCtx) (cu i fuel : Nat) :
    StoreSteps t (runInstructions env tx writable t cu i fuel).txn :=
  (runInstructions_keeps env (storeSteps_inv _ t) (Or.inl hv) tx writable t.stack fuel t cu i
    ⟨.refl, rfl⟩).1

theorem StoreSteps.keys {t0 t : TxnCtx} (h : StoreSteps t0 t) : t.keys = t0.keys := by
  induction h with
  | refl => rfl
  | store idx a _ _ ih => exact ih
  | frame _ _ hk ih => exact hk.trans ih

/-- If execution changed an account's data or owner, or took lamports from
it, then at some point of the execution the account's owner was the
running program.  (The instructions sysvar is exempt.) -/
theorem StoreSteps.changed {t0 t : TxnCtx} (h : StoreSteps t0 t) :
    ∀ (idx : Nat) (old new : Account), t0.accounts[idx]? = some old → t.accounts[idx]? = some new →
      (new.data ≠ old.data ∨ new.owner ≠ old.owner ∨ new.lamports < old.lamports) →
      t0.keys[idx]? ≠ some Pubkey.sysvarInstructions →
      ∃ (t' : TxnCtx) (cur : Account), StoreSteps t0 t' ∧ t'.accounts[idx]? = some cur ∧
        t'.running = some cur.owner := by
  induction h with
  | refl =>
    intro idx old new ho hn hc _
    rw [ho] at hn; cases hn
    rcases hc with hc | hc | hc
    · exact absurd rfl hc
    · exact absurd rfl hc
    · exact absurd hc (Nat.lt_irrefl _)
  | @store t j a hst hj ih =>
    intro idx old new ho hn hc hsys
    by_cases hji : idx = j
    · subst hji
      obtain ⟨rfl, cur, hcur⟩ := TxnCtx.setAccount_get_self hn
      rcases hj cur hcur with ⟨jd, jo, jl⟩ | ⟨hrun, _⟩ | hk
      · -- The store itself changed nothing of the kind: the change is older.
        apply ih idx old cur ho hcur _ hsys
        rcases hc with hc | hc | hc
        · exact Or.inl (jd ▸ hc)
        · exact Or.inr (Or.inl (jo ▸ hc))
        · exact Or.inr (Or.inr (Nat.lt_of_le_of_lt jl hc))
      · exact ⟨t, cur, hst, hcur, hrun⟩
      · rw [hst.keys] at hk; exact absurd hk hsys
    · rw [TxnCtx.setAccount_get_ne t a hji] at hn
      exact ih idx old new ho hn hc hsys
  | frame _ ha _ ih =>
    intro idx old new ho hn hc hsys
    rw [ha] at hn
    exact ih idx old new ho hn hc hsys

/-! ## Accounts of programs the transaction does not name -/

/-- Relative to the accounts `t0` execution started with: an account whose
owner then was none of the transaction's keys still has the data and the
owner it had, and no fewer lamports.  (The instructions sysvar, which the
runtime updates, is exempt.) -/
def ForeignKept (t0 t : TxnCtx) : Prop :=
  t.keys = t0.keys ∧ t.accounts.size = t0.accounts.size ∧
  ∀ (idx : Nat) (old new : Account), t0.accounts[idx]? = some old → t.accounts[idx]? = some new →
    old.owner ∉ t0.keys → t0.keys[idx]? ≠ some Pubkey.sysvarInstructions →
    new.data = old.data ∧ new.owner = old.owner ∧ old.lamports ≤ new.lamports

theorem foreignKept_inv (W : StoreRule) (t0 : TxnCtx) : AccountInv W (ForeignKept t0) where
  frame := by
    intro t t' ha hk ⟨h1, h2, h3⟩
    exact ⟨hk.trans h1, by rw [ha]; exact h2, by rw [ha]; exact h3⟩
  store := by
    intro t idx a hj _ ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [TxnCtx.setAccount] using h2, ?_⟩
    intro j old new hold hnew hown hsys
    by_cases hji : j = idx
    · subst hji
      -- The stored account: the store was justified.
      obtain ⟨rfl, cur, hcur⟩ := TxnCtx.setAccount_get_self hnew
      obtain ⟨hd, ho, hl⟩ := h3 j old cur hold hcur hown hsys
      rcases hj cur hcur with ⟨jd, jo, jl⟩ | ⟨hmem, _⟩ | hk
      · exact ⟨jd.trans hd, jo.trans ho, Nat.le_trans hl jl⟩
      · have hmem := TxnCtx.running_mem hmem
        rw [ho, h1] at hmem; exact absurd hmem hown
      · rw [h1] at hk; exact absurd hk hsys
    · rw [TxnCtx.setAccount_get_ne t a hji] at hnew
      exact h3 j old new hold hnew hown hsys

/-- **A transaction cannot touch the accounts of a program it does not
name.**  Whatever the transaction's programs do, with every syscall and
nested invocation: an account whose owner is not one of the transaction's
keys comes out of execution with the data and owner it had and with no
fewer lamports.  Assumes that `virtual_address_space_adjustments` is not
active (it is not on mainnet); with it, account data can be written through
memory and the statement needs a property of the VM. -/
theorem runInstructions_foreign (env : ExecEnv)
    (hv : env.features.active .virtual_address_space_adjustments = false) (tx : Txn)
    (writable : Array Bool) (t : TxnCtx) (cu i fuel : Nat) :
    ForeignKept t (runInstructions env tx writable t cu i fuel).txn :=
  (runInstructions_keeps env (foreignKept_inv _ t) (Or.inl hv) tx writable t.stack fuel t cu i
    ⟨⟨rfl, rfl, fun _ _ _ ho hn _ _ => by rw [ho] at hn; cases hn; exact ⟨rfl, rfl, Nat.le_refl _⟩⟩,
      rfl⟩).1

end Svm
