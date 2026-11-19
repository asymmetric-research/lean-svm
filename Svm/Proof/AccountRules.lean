import Svm.Spec.Runtime.Borrowed

/-!
# What a program may do to an account

Every change a program makes to an account goes through the operations of
`Svm/Spec/Runtime/Borrowed.lean` (directly for builtin programs, on
deserialization and around invocations for sBPF programs).  The theorems
here state what a successful operation implies:

* lamports can be taken only from an account the program owns, and changed
  only on a writable account;
* data can be replaced or resized only on a writable account the program
  owns;
* the owner can be changed only by the current owner, on a writable
  account whose data is all zero.

These are the per-operation halves of Solana's account access rules; the
transaction-level statement (no account changes unless some instruction was
allowed to change it) builds on them.
-/

namespace Svm.TxnCtx

/-- Data may be changed only on a writable account owned by the running
program. -/
theorem canDataBeChanged_ok {t : TxnCtx} {instr : InstrInfo} {i : Nat}
    (h : t.canDataBeChanged instr i = .ok ()) :
    isWritableIdx instr i = true ∧ t.isOwnedByCurrentProgram instr i = true := by
  unfold canDataBeChanged at h
  split at h
  · rename_i ia acc prog hia hacc hprog
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i hw ho
        refine ⟨by simp [isWritableIdx, hia]; simpa using hw, ?_⟩
        have hacc' : t.instrAcct? instr i = some (ia.indexInTxn, acc) := by
          simp only [instrAccount?, hia, Option.bind_some] at hacc
          simp [instrAcct?, hia, hacc]
        simp [isOwnedByCurrentProgram, hacc', hprog]
        simpa using ho
  · split at h <;> simp at h
  · simp at h

/-- Lamports leave only accounts the program owns, and change only on
writable accounts. -/
theorem setLamports_ok {t t' : TxnCtx} {instr : InstrInfo} {i lamports idx : Nat} {a : Account}
    (ha : t.instrAcct? instr i = some (idx, a))
    (h : t.setLamports instr i lamports = .ok t') :
    (lamports < a.lamports → t.isOwnedByCurrentProgram instr i = true) ∧
    (lamports ≠ a.lamports → isWritableIdx instr i = true) ∧
    t' = (if a.lamports = lamports then t else t.setAccount idx { a with lamports }) := by
  unfold setLamports at h
  simp only [ha, bind, Except.bind, pure, Except.pure] at h
  by_cases h1 : (!t.isOwnedByCurrentProgram instr i && decide (lamports < a.lamports)) = true
  · simp [h1] at h
  · by_cases h2 : (!isWritableIdx instr i) = true
    · simp [h1, h2] at h
    · simp only [h1, h2] at h
      have hw : isWritableIdx instr i = true := by simpa using h2
      refine ⟨?_, fun _ => hw, ?_⟩
      · intro hlt
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_and] at h1
        by_cases ho : t.isOwnedByCurrentProgram instr i = true
        · exact ho
        · exact absurd hlt (h1 (by simpa using ho))
      · by_cases he : a.lamports = lamports
        · simp [he] at h ⊢
          exact h.symm
        · simp [he] at h ⊢
          exact h.symm

/-- Data is replaced only on a writable account the program owns. -/
theorem setDataFromSlice_ok {t t' : TxnCtx} {instr : InstrInfo} {i : Nat} {data : ByteArray}
    (h : t.setDataFromSlice instr i data = .ok t') :
    isWritableIdx instr i = true ∧ t.isOwnedByCurrentProgram instr i = true := by
  unfold setDataFromSlice at h
  cases hr : t.canDataBeResized instr i data.size with
  | error e => simp [hr, bind, Except.bind] at h
  | ok u =>
    unfold canDataBeResized at hr
    cases hacc : t.instrAcct? instr i with
    | none => simp [hacc] at hr
    | some p =>
      simp only [hacc] at hr
      split at hr
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hr
      · split at hr
        · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hr
        · exact canDataBeChanged_ok hr

/-- A successful data write replaces the data at the resolved transaction
index and preserves every other account. Aliased instruction positions
share that same transaction index. -/
theorem setDataFromSlice_accounts {t t' : TxnCtx} {instr : InstrInfo} {i idx : Nat}
    {a : Account} {data : ByteArray} (ha : t.instrAcct? instr i = some (idx, a))
    (h : t.setDataFromSlice instr i data = .ok t') (j : Nat) :
    t'.accounts[j]? = if idx = j then some { a with data } else t.accounts[j]? := by
  have slot : t.accounts[idx]? = some a := by
    obtain ⟨ia, _, lookup⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨acc, found, eq⟩ := Option.map_eq_some_iff.mp lookup
    cases eq
    exact found
  have ⟨bound, _⟩ := Array.getElem?_eq_some_iff.mp slot
  cases perm : t.canDataBeResized instr i data.size with
  | error e => simp [setDataFromSlice, perm, bind, Except.bind] at h
  | ok u =>
    simp [setDataFromSlice, perm, ha, bind, Except.bind, pure, Except.pure] at h
    subst t'
    simp [setAccount, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, bound]

/-- The owner changes only on a writable account the program owns whose
data is all zero. -/
theorem setOwner_ok {t t' : TxnCtx} {instr : InstrInfo} {i idx : Nat} {owner : Pubkey} {a : Account}
    (ha : t.instrAcct? instr i = some (idx, a))
    (h : t.setOwner instr i owner = .ok t') :
    t.isOwnedByCurrentProgram instr i = true ∧ isWritableIdx instr i = true ∧
    a.data.data.any (· ≠ 0) = false := by
  unfold setOwner at h
  simp only [ha, bind, Except.bind, pure, Except.pure] at h
  by_cases h1 : (!t.isOwnedByCurrentProgram instr i) = true
  · simp [h1] at h
  · by_cases h2 : (!isWritableIdx instr i) = true
    · simp [h1, h2] at h
    · cases hc : a.data.data.any (fun x => !decide (x = 0))
      · exact ⟨by simpa using h1, by simpa using h2, by simp⟩
      · have hc' : a.data.data.any (fun x => !decide (x = 0)) 0 a.data.size = true := by simpa using hc
        simp [h1, h2, hc', throw, throwThe, MonadExceptOf.throw] at h

/-! ## One account at a time -/

section Frame
-- The same `simp` call closes several goals here, each using a different
-- part of its argument list.
set_option linter.unusedSimpArgs false

/-- `t'` has as many accounts as `t`, and they agree except at `idx`. -/
def Frame (t t' : TxnCtx) (idx : Nat) : Prop :=
  t'.accounts.size = t.accounts.size ∧ ∀ j, j ≠ idx → t'.accounts[j]? = t.accounts[j]?

theorem Frame.refl (t : TxnCtx) (idx : Nat) : Frame t t idx := ⟨rfl, fun _ _ => rfl⟩

theorem setAccount_frame (t : TxnCtx) (idx : Nat) (a : Account) : Frame t (t.setAccount idx a) idx := by
  refine ⟨by simp [setAccount], fun j hj => ?_⟩
  simp only [setAccount, Array.set!_eq_setIfInBounds]
  exact Array.getElem?_setIfInBounds_ne (Ne.symm hj)

/-- A lamport change touches only the account it names. -/
theorem setLamports_frame {t t' : TxnCtx} {instr : InstrInfo} {i lamports : Nat}
    (h : t.setLamports instr i lamports = .ok t') :
    ∃ idx a, t.instrAcct? instr i = some (idx, a) ∧ Frame t t' idx := by
  cases ha : t.instrAcct? instr i with
  | none => simp [setLamports, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | some p =>
    obtain ⟨idx, a⟩ := p
    refine ⟨idx, a, rfl, ?_⟩
    rw [(setLamports_ok ha h).2.2]
    split
    · exact Frame.refl t idx
    · exact setAccount_frame ..

/-- A data replacement touches only the account it names. -/
theorem setDataFromSlice_frame {t t' : TxnCtx} {instr : InstrInfo} {i : Nat} {data : ByteArray}
    (h : t.setDataFromSlice instr i data = .ok t') :
    ∃ idx a, t.instrAcct? instr i = some (idx, a) ∧ Frame t t' idx := by
  unfold setDataFromSlice at h
  cases hr : t.canDataBeResized instr i data.size with
  | error e => simp [hr, bind, Except.bind] at h
  | ok u =>
    cases ha : t.instrAcct? instr i with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | some p =>
      obtain ⟨idx, a⟩ := p
      simp only [hr, ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨idx, a, rfl, setAccount_frame ..⟩

/-- A resize touches only the account it names, and only a writable
account the program owns. -/
theorem setDataLength_ok {t t' : TxnCtx} {instr : InstrInfo} {i newLen : Nat}
    (h : t.setDataLength instr i newLen = .ok t') :
    (∃ idx a, t.instrAcct? instr i = some (idx, a) ∧ Frame t t' idx) ∧
    isWritableIdx instr i = true ∧ t.isOwnedByCurrentProgram instr i = true := by
  unfold setDataLength at h
  cases hr : t.canDataBeResized instr i newLen with
  | error e => simp [hr, bind, Except.bind] at h
  | ok u =>
    have hch : t.canDataBeChanged instr i = .ok () := by
      unfold canDataBeResized at hr
      cases ha : t.instrAcct? instr i with
      | none => simp [ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hr
      | some p =>
        simp only [ha, bind, Except.bind, pure, Except.pure] at hr
        repeat' split at hr
        all_goals first | (simp [throw, throwThe, MonadExceptOf.throw] at hr; done) | exact hr
    refine ⟨?_, canDataBeChanged_ok hch⟩
    cases ha : t.instrAcct? instr i with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | some p =>
      obtain ⟨idx, a⟩ := p
      simp only [hr, ha, bind, Except.bind, pure, Except.pure] at h
      refine ⟨idx, a, rfl, ?_⟩
      split at h
      · simp only [Except.ok.injEq] at h; subst h; exact Frame.refl t idx
      · simp only [Except.ok.injEq] at h; subst h; exact setAccount_frame ..

/-- An owner change touches only the account it names. -/
theorem setOwner_frame {t t' : TxnCtx} {instr : InstrInfo} {i : Nat} {owner : Pubkey}
    (h : t.setOwner instr i owner = .ok t') :
    ∃ idx a, t.instrAcct? instr i = some (idx, a) ∧ Frame t t' idx := by
  cases ha : t.instrAcct? instr i with
  | none => simp [setOwner, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | some p =>
    obtain ⟨idx, a⟩ := p
    refine ⟨idx, a, rfl, ?_⟩
    unfold setOwner at h
    simp only [ha, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      | (simp only [Except.ok.injEq] at h; subst h; first | exact Frame.refl t idx | exact setAccount_frame ..)

end Frame

end Svm.TxnCtx
