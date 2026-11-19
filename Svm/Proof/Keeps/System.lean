import Svm.Proof.Keeps.Context
import Svm.Spec.Program.System

/-!
# The system program keeps account-table properties

The system program's state is the transaction context together with the
instruction it executes, and its account operations are given that
instruction.  So the property kept is a conjunction: `P` of the transaction
context, and the instruction is the one on top of the stack.
-/

namespace Svm
namespace System

/-- `P` of the transaction context, and the instruction is `i0`. -/
abbrev Q (P : TxnCtx → Prop) (i0 : InstrInfo) : TxnCtx × InstrInfo → Prop :=
  fun s => P (TxnOf.txn s) ∧ s.2 = i0

section
variable {R : TxnCtx × InstrInfo → Prop}

/-! Steps that read the state, pointwise. -/

theorem txn_bind_at {β : Type} {s : TxnCtx × InstrInfo} {f : TxnCtx → M β}
    (h : InvAt R s (f s.1)) : InvAt R s (txn >>= f) := by
  unfold txn
  simp only [bind_assoc, pure_bind]
  exact InvAt.bind_get h

theorem instr_bind_at {β : Type} {s : TxnCtx × InstrInfo} {f : InstrInfo → M β}
    (h : InvAt R s (f s.2)) : InvAt R s (instr >>= f) := by
  unfold instr
  simp only [bind_assoc, pure_bind]
  exact InvAt.bind_get h

theorem setTxn_same_bind {β : Type} {s : TxnCtx × InstrInfo} {f : Unit → M β}
    (h : InvAt R s (f ())) : InvAt R s (setTxn s.1 >>= f) := ⟨h.keep⟩

theorem acctAt_bind_at {β : Type} {s : TxnCtx × InstrInfo} (i : Nat) {f : Account → M β}
    (h : ∀ idx a, s.1.instrAcct? s.2 i = some (idx, a) → InvAt R s (f a)) :
    InvAt R s (acctAt i >>= f) := by
  unfold acctAt
  simp only [bind_assoc]
  apply txn_bind_at
  apply instr_bind_at
  split
  · rename_i idx a ha
    exact InvAt.pure_bind (h idx a ha)
  · exact InvAt.throw_bind

end

/-- The state is `s0`. -/
def Is (s0 : TxnCtx × InstrInfo) : TxnCtx × InstrInfo → Prop := fun s => s = s0

section
variable (s0 : TxnCtx × InstrInfo)
/-! Steps that only read the state. -/
derive_inv_for (Is s0) ro txn
derive_inv_for (Is s0) ro instr
derive_inv_for (Is s0) ro custom
derive_inv_for (Is s0) ro keyAt
derive_inv_for (Is s0) ro acctAt
derive_inv_for (Is s0) ro requireAccts
derive_inv_for (Is s0) ro isSigner
derive_inv_for (Is s0) ro anySigned
derive_inv_for (Is s0) ro createWithSeed
derive_inv_for (Is s0) ro verifySeedAddress
derive_inv_for (Is s0) ro requireKey
derive_inv_for (Is s0) ro requireRecentBlockhashes
derive_inv_for (Is s0) ro requireRent
derive_inv_for (Is s0) ro decodeNonce
end

variable {nx : ByteArray} {P : TxnCtx → Prop} {i0 : InstrInfo}

/-- After reading the transaction context, the rest may use that the
property holds of it. -/
@[inv] theorem bind_txn {β : Type} {f : TxnCtx → M β} (hf : ∀ t, P t → Inv (Q P i0) (f t)) :
    Inv (Q P i0) (txn >>= f) := by
  unfold txn
  simp only [bind_assoc, pure_bind]
  exact Inv.bind_get_and fun s hs _ => hf s.1 hs

/-- An account operation, for the instruction being executed, pointwise. -/
theorem lift_at {s : TxnCtx × InstrInfo} {f : TxnCtx → InstrInfo → Except InstrError TxnCtx}
    (h : ∀ t', P s.1 → f s.1 i0 = .ok t' → P t') : InvAt (Q P i0) s (lift f) := by
  unfold lift
  apply txn_bind_at
  apply instr_bind_at
  apply InvAt.assume
  intro hs
  obtain ⟨hp, hi⟩ := hs
  split
  · rename_i t' he
    unfold setTxn
    apply InvAt.modify
    intro _
    exact ⟨h t' hp (hi ▸ he), hi⟩
  · exact InvAt.throw _

theorem lift_inv {f : TxnCtx → InstrInfo → Except InstrError TxnCtx}
    (h : ∀ t t', P t → f t i0 = .ok t' → P t') : Inv (Q P i0) (lift f) :=
  Inv.of_at fun s => lift_at fun t' hp he => h s.1 t' hp he

@[inv] theorem lift_setLamports_inv (hP : AcctInv nx P) (htop : Top P i0) (i l : Nat) :
    Inv (Q P i0) (lift fun t ins => t.setLamports ins i l) :=
  lift_inv fun _ _ h he => TxnCtx.setLamports_keep hP htop h he

@[inv] theorem lift_setOwner_inv (hP : AcctInv nx P) (htop : Top P i0) (i : Nat) (o : Pubkey) :
    Inv (Q P i0) (lift fun t ins => t.setOwner ins i o) :=
  lift_inv fun _ _ h he => TxnCtx.setOwner_keep hP htop h he

@[inv] theorem lift_canDataBeChanged_inv (i : Nat) :
    Inv (Q P i0) (lift fun t ins => (t.canDataBeChanged ins i).map fun _ => t) := by
  apply lift_inv
  intro t t' h he
  cases hc : t.canDataBeChanged i0 i with
  | error e => simp [hc, Except.map] at he
  | ok u => simp only [hc, Except.map, Except.ok.injEq] at he; subst he; exact h

/-- Giving data to an account that has none: the new data is zeros. -/
theorem setDataLength_empty_keep (hP : AcctInv nx P) (htop : Top P i0) {t t' : TxnCtx} {i n : Nat}
    (h : P t) (he : t.setDataLength i0 i n = .ok t')
    (hempty : ∀ idx a, t.instrAcct? i0 i = some (idx, a) → a.data.size = 0) : P t' := by
  unfold TxnCtx.setDataLength at he
  cases hr : t.canDataBeResized i0 i n with
  | error e => simp [hr, bind, Except.bind] at he
  | ok u =>
    cases ha : t.instrAcct? i0 i with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at he
    | some p =>
      obtain ⟨idx, a⟩ := p
      have hsz := hempty idx a ha
      simp only [hr, ha, bind, Except.bind, pure, Except.pure] at he
      split at he
      · simp only [Except.ok.injEq] at he; subst he; exact h
      · simp only [Except.ok.injEq] at he; subst he
        refine hP.set _ _ _ (TxnCtx.just_owned (t := t) _ (htop t h)
          (TxnCtx.canDataBeResized_owned hr) ha (Or.inl rfl)) ?_ (hP.other t _ rfl rfl rfl h)
        intro _ _ cur hc
        have hcur : cur = a := by
          have := TxnCtx.instrAcct_acc ha
          rw [show ({ t with resizeDelta := t.resizeDelta + ((n : Int) - a.data.size) } : TxnCtx).accounts
            = t.accounts from rfl] at hc
          rw [this] at hc; cases hc; rfl
        subst hcur
        exact Or.inr (Or.inr (Or.inl ⟨hsz, ByteArray.allZero_resize_of_empty n hsz⟩))

/-- Giving data to an account that was just seen to have none. -/
@[inv] theorem lift_setDataLength_at (hP : AcctInv nx P) (htop : Top P i0) {s : TxnCtx × InstrInfo}
    (i n : Nat) (hempty : ∀ idx a, s.1.instrAcct? s.2 i = some (idx, a) → a.data.size = 0) :
    InvAt (Q P i0) s (lift fun t ins => t.setDataLength ins i n) := by
  apply InvAt.assume
  intro hs
  apply lift_at
  intro t' hp he
  exact setDataLength_empty_keep hP htop hp he (by rw [← hs.2]; exact hempty)

/-- The nonce state is written into the account `canDataBeChanged` allowed
on the same state, over its data; `hr` says the state written is one the
rules allow for that data. -/
@[inv] theorem setNonceState_at (hP : AcctInv nx P) (htop : Top P i0) {s : TxnCtx × InstrInfo} (i : Nat)
    (ns : NonceState)
    (hr : ∀ idx a, s.1.instrAcct? s.2 i = some (idx, a) → NonceRule nx a.data ns) :
    InvAt (Q P i0) s (setNonceState i ns) := by
  unfold setNonceState
  unfold lift
  simp only [bind_assoc]
  apply txn_bind_at
  apply instr_bind_at
  cases hc : s.1.canDataBeChanged s.2 i with
  | error e => simp only [Except.map]; exact InvAt.throw_bind
  | ok u =>
    simp only [Except.map]
    apply setTxn_same_bind
    apply acctAt_bind_at
    intro idx0 a ha0
    have tail : ns.encode.size ≤ a.data.size → InvAt (Q P i0) s (do
        let t ← txn
        let ins ← instr
        match t.instrAcct? ins i with
          | some (idx, _) => do
            let t ← txn
            setTxn (t.setAccount idx
              { a with data := ns.encode.copySlice 0 a.data 0 ns.encode.size })
          | _ => throw InstrError.missingAccount : M Unit) := by
      intro hsz
      apply txn_bind_at
      apply instr_bind_at
      split
      · rename_i idx cur ha
        apply txn_bind_at
        unfold setTxn
        apply InvAt.modify
        intro hs
        obtain ⟨hp, hi⟩ := hs
        have ht : s.1.stack.head?.map (·.instr.programIdx) = some s.2.programIdx := by
          rw [hi]; exact htop _ hp
        -- The account read first is the one written.
        have hcur : cur = a := by rw [ha0] at ha; cases ha; rfl
        refine ⟨hP.set s.1 idx _ (TxnCtx.just_checked _ ht hc ha (by rw [hcur])) ?_ hp, hi⟩
        intro _ _ cur' hc'
        have : cur' = a := by
          rw [TxnCtx.instrAcct_acc ha, hcur] at hc'; cases hc'; rfl
        subst this
        exact Or.inr (Or.inr (Or.inr ⟨ns, hsz, rfl, hr idx0 cur' ha0⟩))
      · exact InvAt.throw _
    split
    · exact InvAt.throw_bind
    · rename_i hsz
      exact tail (Nat.le_of_not_lt hsz)

/-- Writing the uninitialized state. -/
@[inv] theorem setNonceState_none_inv (hP : AcctInv nx P) (htop : Top P i0) (i v : Nat) :
    Inv (Q P i0) (setNonceState i { version := v, data := none }) :=
  Inv.of_at fun _ => setNonceState_at hP htop i _ fun _ _ _ => Or.inl rfl

/-- Writing a current state whose nonce is the durable nonce of the newest
blockhash. -/
@[inv] theorem setNonceState_next_inv (hP : AcctInv nx P) (htop : Top P i0) (i : Nat) (auth : Pubkey)
    (bh : ByteArray) (lps : Nat) (hnx : nx = durableNonce bh) :
    Inv (Q P i0) (setNonceState i { version := 1, data := some (auth, durableNonce bh, lps) }) :=
  Inv.of_at fun _ => setNonceState_at hP htop i _ fun _ _ _ =>
    Or.inr (Or.inl ⟨rfl, auth, lps, by rw [hnx]⟩)

/-! Read-only steps, pointwise, for the places where a write follows a check
on the same state. -/

section
variable {R : TxnCtx × InstrInfo → Prop} {β : Type} {s : TxnCtx × InstrInfo}

@[inv] theorem acctAt_bind_at' (i : Nat) {f : Account → M β}
    (h : ∀ idx a, s.1.instrAcct? s.2 i = some (idx, a) → InvAt R s (f a)) :
    InvAt R s (acctAt i >>= f) := acctAt_bind_at i h

@[inv] theorem anySigned_bind_at (k : Pubkey) {f : Bool → M β} (h : ∀ b, InvAt R s (f b)) :
    InvAt R s (anySigned k >>= f) :=
  InvAt.bind_ro (fun s0 => anySigned_ro s0 k) h

@[inv] theorem requireAccts_bind_at (n : Nat) {f : Unit → M β} (h : ∀ u, InvAt R s (f u)) :
    InvAt R s (requireAccts n >>= f) :=
  InvAt.bind_ro (fun s0 => requireAccts_ro s0 n) h

@[inv] theorem instr_bind_at' {f : InstrInfo → M β} (h : InvAt R s (f s.2)) :
    InvAt R s (instr >>= f) := instr_bind_at h

@[inv] theorem custom_bind_at (c : U32) {α : Type} {f : α → M β} : InvAt R s (custom c >>= f) := by
  unfold custom
  exact InvAt.throw_bind

@[inv] theorem custom_at (c : U32) : InvAt R s (custom c : M β) := by
  unfold custom
  exact InvAt.throw _

/-- The nonce state read is the decoding of the account's data. -/
@[inv] theorem decodeNonce_bind_at (i : Nat) {f : NonceState → M β}
    (h : ∀ idx a st, s.1.instrAcct? s.2 i = some (idx, a) → NonceState.decode a.data = some st →
      InvAt R s (f st)) : InvAt R s (decodeNonce i >>= f) := by
  unfold decodeNonce
  simp only [bind_assoc]
  apply acctAt_bind_at
  intro idx a ha
  split
  · rename_i st hst
    exact InvAt.pure_bind (h idx a st ha hst)
  · exact InvAt.throw_bind

end

section
-- The generated lemmas all take the same hypotheses, used or not.
set_option linter.unusedSectionVars false
variable (hP : AcctInv nx P) (htop : Top P i0)
include hP htop

derive_inv_for (Q P i0) inv txn
derive_inv_for (Q P i0) inv instr
derive_inv_for (Q P i0) inv custom
derive_inv_for (Q P i0) inv keyAt
derive_inv_for (Q P i0) inv acctAt
derive_inv_for (Q P i0) inv requireAccts
derive_inv_for (Q P i0) inv isSigner
derive_inv_for (Q P i0) inv anySigned
derive_inv_for (Q P i0) inv setLamports
derive_inv_for (Q P i0) inv checkedAdd
derive_inv_for (Q P i0) inv checkedSub
derive_inv_for (Q P i0) inv createWithSeed
derive_inv_for (Q P i0) inv verifySeedAddress
derive_inv_for (Q P i0) inv transferVerified
derive_inv_for (Q P i0) inv transfer


/-- Allocation gives data to an account that has none. -/
@[inv] theorem allocate_inv (i space : Nat) (authority : Pubkey) :
    Inv (Q P i0) (allocate i space authority) := by
  unfold allocate
  apply Inv.of_at
  intro s
  inv_auto
  -- The account that gets data is the one just seen to have none.
  rename_i idx a ha hcond _ idx' a' ha'
  rw [ha] at ha'
  cases ha'
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Decidable.not_not] at hcond
  exact hcond.1

derive_inv_for (Q P i0) inv assign
derive_inv_for (Q P i0) inv allocateAndAssign
derive_inv_for (Q P i0) inv createAccount
derive_inv_for (Q P i0) inv requireKey
derive_inv_for (Q P i0) inv requireRecentBlockhashes
derive_inv_for (Q P i0) inv requireRent
derive_inv_for (Q P i0) inv decodeNonce
derive_inv_for (Q P i0) inv withdrawNonce

/-- Changing the authority keeps the stored nonce. -/
@[inv] theorem authorizeNonce_inv (authority : Pubkey) : Inv (Q P i0) (authorizeNonce authority) := by
  unfold authorizeNonce
  apply Inv.of_at
  intro s
  inv_auto
  -- The state written is the one read from the same account.
  rename_i idx a st ha hdec _ auth nonce lps hdata _ _ idx' a' ha'
  rw [ha] at ha'
  cases ha'
  exact Or.inr (Or.inr (Or.inl ⟨st, auth, nonce, lps, authority, hdec, hdata, rfl⟩))

/-- Upgrading a legacy nonce state. -/
@[inv] theorem upgradeNonce_inv : Inv (Q P i0) upgradeNonce := by
  unfold upgradeNonce
  apply Inv.of_at
  intro s
  inv_auto
  rename_i idx a st ha hdec hver _ auth nonce lps hdata idx' a' ha'
  rw [ha] at ha'
  cases ha'
  exact Or.inr (Or.inr (Or.inr ⟨st, auth, nonce, lps, hdec, Decidable.not_not.mp hver, hdata, rfl⟩))

end

/-! The instructions that write the durable nonce of the newest blockhash. -/

section
set_option linter.unusedSectionVars false
variable (hP : AcctInv nx P) (htop : Top P i0) (env : Env)
  (hnx : nx = durableNonce env.lastBlockhash.1)
include hP htop hnx

/-- Writing a current state whose nonce is the durable nonce of the newest
blockhash, as the instructions name it. -/
@[inv] theorem setNonceState_last_inv (i : Nat) (auth : Pubkey) {bh : ByteArray} {lps : Nat}
    (he : env.lastBlockhash = (bh, lps)) :
    Inv (Q P i0) (setNonceState i { version := 1, data := some (auth, durableNonce bh, lps) }) :=
  setNonceState_next_inv hP htop i auth bh lps (by rw [hnx, he])

@[inv] theorem advanceNonce_inv : Inv (Q P i0) (advanceNonce env) := by
  unfold advanceNonce
  inv_auto

@[inv] theorem initializeNonce_inv (authority : Pubkey) :
    Inv (Q P i0) (initializeNonce env authority) := by
  unfold initializeNonce
  inv_auto

/-- The system program keeps `P`. -/
theorem execute_inv (data : ByteArray) : Inv (Q P i0) (execute env data) := by
  unfold execute
  inv_auto

end

end System
end Svm
