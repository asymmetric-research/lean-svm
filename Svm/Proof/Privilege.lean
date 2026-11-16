import Svm.Spec.Runtime.Invoke

/-!
# No privilege escalation across invocations

A program can only pass on privileges it has.  If `prepareInstruction`
builds a callee instruction, then every account of that instruction is an
account of the caller's instruction, is writable only if it is writable
there, and is a signer only if it is a signer there or one of the program
derived addresses the caller signs for; and the invoked program is itself
an account of the caller's instruction.

`prepareInstruction` is the only way an invoked instruction comes into
being (the invoke syscalls and the builtin programs' invocations both go
through it), so this is the model's statement of Solana's rule that
privileges do not grow down the call chain.
-/

namespace Svm

/-- Successful `mapM` in `Except`: every output comes from some input. -/
theorem List.mapM_except_ok {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (l' : List β), l.mapM f = .ok l' → ∀ y ∈ l', ∃ x ∈ l, f x = .ok y := by
  intro l
  induction l with
  | nil =>
    intro l' h y hy
    simp [List.mapM_nil, pure, Except.pure] at h
    subst h
    simp at hy
  | cons a as ih =>
    intro l' h y hy
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | error e => simp [hfa, bind, Except.bind] at h
    | ok b =>
      cases hrest : as.mapM f with
      | error e => simp [hfa, hrest, bind, Except.bind] at h
      | ok bs =>
        simp [hfa, hrest, bind, Except.bind, pure, Except.pure] at h
        subst h
        cases hy with
        | head => exact ⟨a, by simp, hfa⟩
        | tail _ hy' =>
          obtain ⟨x, hx, hfx⟩ := ih bs hrest y hy'
          exact ⟨x, by simp [hx], hfx⟩

/-- What `checkPrivileges` guarantees when it succeeds. -/
theorem checkPrivileges_ok {t : TxnCtx} {caller : InstrInfo} {signers : Array ByteArray}
    {writable signer : Bool} {idx c : Nat}
    (h : checkPrivileges t caller signers writable signer idx = .ok c) :
    caller.accounts.findIdx? (·.indexInTxn == idx) = some c ∧
    (writable = true → TxnCtx.isWritableIdx caller c = true) ∧
    (signer = true → TxnCtx.isSignerIdx caller c = true ∨
      signers.contains ((t.keys[idx]?.map (·.bytes)).getD ByteArray.empty) = true) := by
  unfold checkPrivileges at h
  split at h
  · simp at h
  · rename_i c' hc
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i hw hs
        simp only [Except.ok.injEq] at h
        subst h
        refine ⟨hc, ?_, ?_⟩
        · intro hwr
          simpa [hwr] using hw
        · intro hsg
          rcases Bool.eq_false_or_eq_true (TxnCtx.isSignerIdx caller c') with hA | hA
          · exact Or.inl hA
          · right
            simpa [hsg, hA] using hs

/-- **No privilege escalation.**  Every account of an invoked instruction
is an account of the caller's instruction with at least the privileges the
callee gets, except that the caller may sign for its program derived
addresses. -/
theorem prepareInstruction_no_escalation {t : TxnCtx} {caller callee : InstrInfo}
    {ci : CpiInstr} {signers : Array ByteArray}
    (h : prepareInstruction t caller ci signers = .ok callee) :
    ∀ a ∈ callee.accounts.toList,
      caller.accounts.findIdx? (·.indexInTxn == a.indexInTxn) = some a.indexInCaller ∧
      (a.isWritable = true → TxnCtx.isWritableIdx caller a.indexInCaller = true) ∧
      (a.isSigner = true → TxnCtx.isSignerIdx caller a.indexInCaller = true ∨
        signers.contains ((t.keys[a.indexInTxn]?.map (·.bytes)).getD ByteArray.empty) = true) := by
  intro a ha
  unfold prepareInstruction at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp at h
      · rename_i accounts hacc
        split at h
        · simp at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          have ha' : a ∈ accounts := by simpa using ha
          obtain ⟨idx, _, hf⟩ := List.mapM_except_ok _ _ _ hacc a ha'
          split at hf
          · simp at hf
          · rename_i c hc
            simp only [pure, Except.pure, Except.ok.injEq] at hf
            subst hf
            exact checkPrivileges_ok hc
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The invoked program is an account of the caller's instruction. -/
theorem prepareInstruction_program_in_caller {t : TxnCtx} {caller callee : InstrInfo}
    {ci : CpiInstr} {signers : Array ByteArray}
    (h : prepareInstruction t caller ci signers = .ok callee) :
    caller.accounts.any (·.indexInTxn == callee.programIdx) = true := by
  unfold prepareInstruction at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i hprog
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          simpa using hprog
    · simp [throw, throwThe, MonadExceptOf.throw] at h

end Svm
