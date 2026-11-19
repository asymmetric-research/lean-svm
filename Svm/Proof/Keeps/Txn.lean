import Svm.Proof.Keeps.Executor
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
theorem runInstructions_keeps (env : ExecEnv) (hG : AcctRule (System.durableNonce env.lastBlockhash.1) G)
    (hm : MemSafe G env.features) (tx : Txn)
    (writable : Array Bool) (S : List InstrFrame) :
    ∀ (fuel : Nat) (t : TxnCtx) (cu i : Nat), Framed G S t →
      Framed G S (runInstructions env tx writable t cu i fuel).1 := by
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
theorem sizeFree (n : Nat) : Free (fun t => t.accounts.size = n) := by
  intro t idx a h; simpa [TxnCtx.setAccount] using h

theorem sizeRule (nx : ByteArray) (n : Nat) : AcctRule nx (fun t => t.accounts.size = n) where
  set := fun t idx a _ _ h => sizeFree n t idx a h
  frame := by intro t t' he _ h; rw [he]; exact h

/-- Execution returns as many accounts as it was given. -/
theorem runInstructions_size (env : ExecEnv) (tx : Txn) (writable : Array Bool) (t : TxnCtx)
    (cu i fuel : Nat) : (runInstructions env tx writable t cu i fuel).1.accounts.size = t.accounts.size :=
  (runInstructions_keeps env (sizeRule _ t.accounts.size) (Or.inr (sizeFree _)) tx writable t.stack
    fuel t cu i ⟨rfl, rfl⟩).1

/-- A transaction that ran has as many accounts after as before. -/
theorem executeAdmitted_after_size (bank : Bank) (tx : Txn) (a : Admitted)
    (hbase : a.base.stage = .rejected) :
    (executeAdmitted bank tx a).stage = .executed →
      (executeAdmitted bank tx a).after.size = a.before.size := by
  unfold executeAdmitted
  simp only []
  repeat' split
  all_goals first
    | (intro hs; simp [hbase] at hs; done)
    | (intro _; simp [runInstructions_size, Admitted.instructionContext])

/-! ## Who may change an account -/

/-- `t` is reached from `t0` by stores the account rules allow and by
changes that leave the accounts and the keys alone. -/
inductive Steps (t0 : TxnCtx) : TxnCtx → Prop
  | refl : Steps t0 t0
  | store {t : TxnCtx} (idx : Nat) (a : Account) : Steps t0 t → Just t idx a → Steps t0 (t.setAccount idx a)
  | other {t t' : TxnCtx} : Steps t0 t → t'.accounts = t.accounts → t'.keys = t.keys → Steps t0 t'

theorem stepsRule (nx : ByteArray) (t0 : TxnCtx) : AcctRule nx (Steps t0) where
  set := fun _ idx a hj _ h => .store idx a h hj
  frame := fun _ _ ha hk h => .other h ha hk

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
    Steps t (runInstructions env tx writable t cu i fuel).1 :=
  (runInstructions_keeps env (stepsRule _ t) (Or.inl hv) tx writable t.stack fuel t cu i
    ⟨.refl, rfl⟩).1

theorem Steps.keys {t0 t : TxnCtx} (h : Steps t0 t) : t.keys = t0.keys := by
  induction h with
  | refl => rfl
  | store idx a _ _ ih => exact ih
  | other _ _ hk ih => exact hk.trans ih

/-- If execution changed an account's data or owner, or took lamports from
it, then at some point of the execution the account's owner was the
running program.  (The instructions sysvar is exempt.) -/
theorem Steps.changed {t0 t : TxnCtx} (h : Steps t0 t) :
    ∀ (idx : Nat) (old new : Account), t0.accounts[idx]? = some old → t.accounts[idx]? = some new →
      (new.data ≠ old.data ∨ new.owner ≠ old.owner ∨ new.lamports < old.lamports) →
      t0.keys[idx]? ≠ some Pubkey.sysvarInstructions →
      ∃ (t' : TxnCtx) (cur : Account), Steps t0 t' ∧ t'.accounts[idx]? = some cur ∧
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
      have hlt : idx < t.accounts.size := by
        rcases Nat.lt_or_ge idx t.accounts.size with h | h
        · exact h
        · simp [TxnCtx.setAccount, h] at hn
      have hcur : t.accounts[idx]? = some t.accounts[idx] := Array.getElem?_eq_getElem hlt
      have hnew : new = a := by
        simpa [TxnCtx.setAccount, Array.set!_eq_setIfInBounds, hlt] using hn.symm
      subst hnew
      rcases hj t.accounts[idx] hcur with ⟨jd, jo, jl⟩ | ⟨hrun, _⟩ | hk
      · -- The store itself changed nothing of the kind: the change is older.
        apply ih idx old t.accounts[idx] ho hcur _ hsys
        rcases hc with hc | hc | hc
        · exact Or.inl (jd ▸ hc)
        · exact Or.inr (Or.inl (jo ▸ hc))
        · exact Or.inr (Or.inr (Nat.lt_of_le_of_lt jl hc))
      · exact ⟨t, t.accounts[idx], hst, hcur, hrun⟩
      · rw [hst.keys] at hk; exact absurd hk hsys
    · have hsame : (t.setAccount j a).accounts[idx]? = t.accounts[idx]? := by
        simp only [TxnCtx.setAccount, Array.set!_eq_setIfInBounds]
        exact Array.getElem?_setIfInBounds_ne (Ne.symm hji)
      rw [hsame] at hn
      exact ih idx old new ho hn hc hsys
  | other _ ha _ ih =>
    intro idx old new ho hn hc hsys
    rw [ha] at hn
    exact ih idx old new ho hn hc hsys

/-- The running program is one of the transaction's keys. -/
theorem TxnCtx.running_mem {t : TxnCtx} {k : Pubkey} (h : t.running = some k) : k ∈ t.keys := by
  unfold TxnCtx.running at h
  cases hs : t.stack.head? with
  | none => simp [hs] at h
  | some f =>
    simp only [hs, Option.bind_some] at h
    exact Array.mem_of_getElem? h

/-! ## Accounts of programs the transaction does not name -/

/-- Relative to the accounts `t0` execution started with: an account whose
owner then was none of the transaction's keys still has the data and the
owner it had, and no fewer lamports.  (The instructions sysvar, which the
runtime updates, is exempt.) -/
def Foreign (t0 t : TxnCtx) : Prop :=
  t.keys = t0.keys ∧ t.accounts.size = t0.accounts.size ∧
  ∀ (idx : Nat) (old new : Account), t0.accounts[idx]? = some old → t.accounts[idx]? = some new →
    old.owner ∉ t0.keys → t0.keys[idx]? ≠ some Pubkey.sysvarInstructions →
    new.data = old.data ∧ new.owner = old.owner ∧ old.lamports ≤ new.lamports

theorem foreignRule (nx : ByteArray) (t0 : TxnCtx) : AcctRule nx (Foreign t0) where
  frame := by
    intro t t' ha hk ⟨h1, h2, h3⟩
    exact ⟨hk.trans h1, by rw [ha]; exact h2, by rw [ha]; exact h3⟩
  set := by
    intro t idx a hj _ ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [TxnCtx.setAccount] using h2, ?_⟩
    intro j old new hold hnew hown hsys
    by_cases hji : j = idx
    · subst hji
      -- The stored account: the store was justified.
      have hlt : j < t.accounts.size := by
        rcases Nat.lt_or_ge j t.accounts.size with h | h
        · exact h
        · simp [TxnCtx.setAccount, h] at hnew
      have hcur : t.accounts[j]? = some t.accounts[j] := Array.getElem?_eq_getElem hlt
      have hnew' : new = a := by
        simpa [TxnCtx.setAccount, Array.set!_eq_setIfInBounds, hlt] using hnew.symm
      subst hnew'
      obtain ⟨hd, ho, hl⟩ := h3 j old t.accounts[j] hold hcur hown hsys
      rcases hj t.accounts[j] hcur with ⟨jd, jo, jl⟩ | ⟨hmem, _⟩ | hk
      · exact ⟨jd.trans hd, jo.trans ho, Nat.le_trans hl jl⟩
      · have hmem := TxnCtx.running_mem hmem
        rw [ho, h1] at hmem; exact absurd hmem hown
      · rw [h1] at hk; exact absurd hk hsys
    · have hsame : (t.setAccount idx a).accounts[j]? = t.accounts[j]? := by
        simp only [TxnCtx.setAccount, Array.set!_eq_setIfInBounds]
        exact Array.getElem?_setIfInBounds_ne (Ne.symm hji)
      rw [hsame] at hnew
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
    Foreign t (runInstructions env tx writable t cu i fuel).1 :=
  (runInstructions_keeps env (foreignRule _ t) (Or.inl hv) tx writable t.stack fuel t cu i
    ⟨⟨rfl, rfl, fun _ _ _ ho hn _ _ => by rw [ho] at hn; cases hn; exact ⟨rfl, rfl, Nat.le_refl _⟩⟩,
      rfl⟩).1

end Svm
