import Svm.Proof.Exec.Context
import Svm.Spec.Program.System
import Svm.Proof.Lib.Bytes

/-!
# The system program keeps account-table properties

Unlike other programs, the system program's code is part of the runtime,
so what it writes is known: `SystemWrite nx` describes every data change it
makes (zeros into an empty account, or a nonce state), with `nx` the
durable nonce of the newest blockhash.  The proofs here show that its
stores satisfy that rule, which is what `CtxInv (SystemWrite nx)` asks of
them.

The system program's state is the transaction context together with the
instruction it executes, and its account operations are given that
instruction.  So the property kept is a conjunction: `P` of the transaction
context, and the instruction is the one on top of the stack (`SystemInv`).
-/

namespace Svm

/-- The nonce states the system program writes over the data `cur` of an
account, with `nx` the durable nonce of the newest blockhash: the
uninitialized state; a current state with the nonce `nx`; the stored state
under another authority; the upgrade of a stored legacy state. -/
def NonceWrite (nx cur : ByteArray) (st : System.NonceState) : Prop :=
  st.data = none ∨
  (st.version = 1 ∧ ∃ auth lps, st.data = some (auth, nx, lps)) ∨
  (∃ s0 auth nonce lps auth', System.NonceState.decode cur = some s0 ∧
    s0.data = some (auth, nonce, lps) ∧ st = { version := s0.version, data := some (auth', nonce, lps) }) ∨
  (∃ s0 auth nonce lps, System.NonceState.decode cur = some s0 ∧ s0.version = 0 ∧
    s0.data = some (auth, nonce, lps) ∧
    st = { version := 1, data := some (auth, System.durableNonce nonce, lps) })

/-- What the system program writes into an account whose data it changes:
zeros, if the account had no data; or a nonce state over the start of the
data. -/
def SystemWrite (nx : ByteArray) : StoreRule := fun t idx a =>
  ∀ cur, t.accounts[idx]? = some cur →
    (cur.data.size = 0 ∧ a.data.AllZero) ∨
    ∃ st : System.NonceState, st.encode.size ≤ cur.data.size ∧
      a.data = st.encode.copySlice 0 cur.data 0 st.encode.size ∧ NonceWrite nx cur.data st

namespace System

/-- `P` of the transaction context, and the instruction is `i0`. -/
abbrev SystemInv (P : TxnCtx → Prop) (i0 : InstrInfo) : TxnCtx × InstrInfo → Prop :=
  fun s => P (TxnOf.txn s) ∧ s.2 = i0

/-! ## What the system program's steps read

A step that only reads is described by what it returns (`Reads`).  The
`*_bind_at` and `*_bind_ok` forms below state that result in the shape the
proofs use, for pointwise goals (`InvAt`) and success postconditions
(`OkAt`). -/

section
variable {α β : Type} {s : TxnCtx × InstrInfo}

@[inv] theorem txn_reads : Reads txn (fun s => .ok s.1) := fun _ => rfl

@[inv] theorem instr_reads : Reads instr (fun s => .ok s.2) := fun _ => rfl

@[inv] theorem custom_reads (c : U32) : Reads (custom c : M α) (fun _ => .error (.custom c)) :=
  fun _ => rfl

/-- What `acctAt i` returns: the instruction's `i`-th account. -/
def acctResult (s : TxnCtx × InstrInfo) (i : Nat) : Except InstrError Account :=
  match s.1.instrAcct? s.2 i with
  | some (_, a) => .ok a
  | none => .error .missingAccount

@[inv] theorem acctAt_reads (i : Nat) : Reads (acctAt i) (acctResult · i) := by
  intro s
  unfold acctAt acctResult txn instr
  simp only [bind_assoc, pure_bind]
  show (match s.1.instrAcct? s.2 i with
    | some (_, a) => (pure a : M Account)
    | _ => throw InstrError.missingAccount).run.run s = _
  cases s.1.instrAcct? s.2 i with
  | none => rfl
  | some p => rfl

theorem acctResult_ok {i : Nat} {a : Account} (h : acctResult s i = .ok a) :
    ∃ idx, s.1.instrAcct? s.2 i = some (idx, a) := by
  unfold acctResult at h
  split at h
  · rename_i idx a' ha
    cases h
    exact ⟨idx, ha⟩
  · cases h

theorem setTxn_same {f : Unit → M β} {R : TxnCtx × InstrInfo → Prop} (h : InvAt R s (f ())) :
    InvAt R s (setTxn s.1 >>= f) := ⟨h.keep⟩

theorem setTxn_same_ok {f : Unit → M β} {Q : TxnCtx × InstrInfo → Prop} (h : OkAt Q s (f ())) :
    OkAt Q s (setTxn s.1 >>= f) := ⟨h.ok⟩

variable {R : TxnCtx × InstrInfo → Prop}

theorem txn_bind_at {f : TxnCtx → M β} (h : InvAt R s (f s.1)) : InvAt R s (txn >>= f) :=
  InvAt.bind_value txn_reads h

theorem instr_bind_at {f : InstrInfo → M β} (h : InvAt R s (f s.2)) : InvAt R s (instr >>= f) :=
  InvAt.bind_value instr_reads h

@[inv] theorem acctAt_bind_at (i : Nat) {f : Account → M β}
    (h : ∀ idx a, s.1.instrAcct? s.2 i = some (idx, a) → InvAt R s (f a)) :
    InvAt R s (acctAt i >>= f) :=
  InvAt.bind_reads (acctAt_reads i) fun a ha => let ⟨idx, h'⟩ := acctResult_ok ha; h idx a h'

theorem txn_bind_ok {f : TxnCtx → M β} (h : OkAt R s (f s.1)) : OkAt R s (txn >>= f) :=
  OkAt.bind_value txn_reads h

theorem instr_bind_ok {f : InstrInfo → M β} (h : OkAt R s (f s.2)) : OkAt R s (instr >>= f) :=
  OkAt.bind_value instr_reads h

@[inv] theorem acctAt_bind_ok (i : Nat) {f : Account → M β}
    (h : ∀ idx a, s.1.instrAcct? s.2 i = some (idx, a) → OkAt R s (f a)) :
    OkAt R s (acctAt i >>= f) :=
  OkAt.bind_reads (acctAt_reads i) fun a ha => let ⟨idx, h'⟩ := acctResult_ok ha; h idx a h'

end

/-! Steps that only read the state. -/

derive_ro txn
derive_ro instr
derive_ro custom
derive_ro keyAt
derive_ro acctAt
derive_ro requireAccts
derive_ro isSigner
derive_ro anySigned
derive_ro createWithSeed
derive_ro verifySeedAddress
derive_ro requireKey
derive_ro requireRecentBlockhashes
derive_ro requireRent
derive_ro decodeNonce

variable {nx : ByteArray} {P : TxnCtx → Prop} {i0 : InstrInfo}

/-- After reading the transaction context, the rest may use that the
property holds of it. -/
@[inv] theorem bind_txn {β : Type} {f : TxnCtx → M β} (hf : ∀ t, P t → Inv (SystemInv P i0) (f t)) :
    Inv (SystemInv P i0) (txn >>= f) := by
  unfold txn
  simp only [bind_assoc, pure_bind]
  exact Inv.bind_get_and fun s hs _ => hf s.1 hs

/-- An account operation, for the instruction being executed, pointwise. -/
theorem lift_at {s : TxnCtx × InstrInfo} {f : TxnCtx → InstrInfo → Except InstrError TxnCtx}
    (h : ∀ t', P s.1 → f s.1 i0 = .ok t' → P t') : InvAt (SystemInv P i0) s (lift f) := by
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
    (h : ∀ t t', P t → f t i0 = .ok t' → P t') : Inv (SystemInv P i0) (lift f) :=
  Inv.of_at fun s => lift_at fun t' hp he => h s.1 t' hp he

@[inv] theorem lift_setLamports_inv (hP : CtxInv (SystemWrite nx) P) (htop : InstrOnTop P i0) (i l : Nat) :
    Inv (SystemInv P i0) (lift fun t ins => t.setLamports ins i l) :=
  lift_inv fun _ _ h he => TxnCtx.setLamports_keep hP htop h he

@[inv] theorem lift_setOwner_inv (hP : CtxInv (SystemWrite nx) P) (htop : InstrOnTop P i0) (i : Nat) (o : Pubkey) :
    Inv (SystemInv P i0) (lift fun t ins => t.setOwner ins i o) :=
  lift_inv fun _ _ h he => TxnCtx.setOwner_keep hP htop h he

@[inv] theorem lift_canDataBeChanged_inv (i : Nat) :
    Inv (SystemInv P i0) (lift fun t ins => (t.canDataBeChanged ins i).map fun _ => t) := by
  apply lift_inv
  intro t t' h he
  cases hc : t.canDataBeChanged i0 i with
  | error e => simp [hc, Except.map] at he
  | ok u => simp only [hc, Except.map, Except.ok.injEq] at he; subst he; exact h

/-- Giving data to an account that has none: the new data is zeros. -/
theorem setDataLength_empty_keep (hP : CtxInv (SystemWrite nx) P) (htop : InstrOnTop P i0) {t t' : TxnCtx} {i n : Nat}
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
        refine hP.store _ _ _ (AllowedStore.of_owned (t := t) _ (htop t h)
          (TxnCtx.canDataBeResized_owned hr) ha (Or.inl rfl)) ?_ (hP.frame t _ rfl rfl rfl h)
        intro _ _ _ _ cur hc
        have hcur : cur = a := by
          have := TxnCtx.instrAcct_acc ha
          rw [show ({ t with resizeDelta := t.resizeDelta + ((n : Int) - a.data.size) } : TxnCtx).accounts
            = t.accounts from rfl] at hc
          rw [this] at hc; cases hc; rfl
        subst hcur
        exact Or.inl ⟨hsz, ByteArray.allZero_resize_of_empty n hsz⟩

/-- Giving data to an account that was just seen to have none. -/
@[inv] theorem lift_setDataLength_at (hP : CtxInv (SystemWrite nx) P) (htop : InstrOnTop P i0) {s : TxnCtx × InstrInfo}
    (i n : Nat) (hempty : ∀ idx a, s.1.instrAcct? s.2 i = some (idx, a) → a.data.size = 0) :
    InvAt (SystemInv P i0) s (lift fun t ins => t.setDataLength ins i n) := by
  apply InvAt.assume
  intro hs
  apply lift_at
  intro t' hp he
  exact setDataLength_empty_keep hP htop hp he (by rw [← hs.2]; exact hempty)

/-- The nonce state is written into the account `canDataBeChanged` allowed
on the same state, over its data; `hr` says the state written is one the
rules allow for that data. -/
@[inv] theorem setNonceState_at (hP : CtxInv (SystemWrite nx) P) (htop : InstrOnTop P i0) {s : TxnCtx × InstrInfo} (i : Nat)
    (ns : NonceState)
    (hr : ∀ idx a, s.1.instrAcct? s.2 i = some (idx, a) → NonceWrite nx a.data ns) :
    InvAt (SystemInv P i0) s (setNonceState i ns) := by
  unfold setNonceState
  unfold lift
  simp only [bind_assoc]
  apply txn_bind_at
  apply instr_bind_at
  cases hc : s.1.canDataBeChanged s.2 i with
  | error e => simp only [Except.map]; exact InvAt.throw_bind
  | ok u =>
    simp only [Except.map]
    apply setTxn_same
    apply acctAt_bind_at
    intro idx0 a ha0
    have tail : ns.encode.size ≤ a.data.size → InvAt (SystemInv P i0) s (do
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
        refine ⟨hP.store s.1 idx _ (AllowedStore.of_checked _ ht hc ha (by rw [hcur])) ?_ hp, hi⟩
        intro _ _ _ _ cur' hc'
        have : cur' = a := by
          rw [TxnCtx.instrAcct_acc ha, hcur] at hc'; cases hc'; rfl
        subst this
        exact Or.inr ⟨ns, hsz, rfl, hr idx0 cur' ha0⟩
      · exact InvAt.throw _
    split
    · exact InvAt.throw_bind
    · rename_i hsz
      exact tail (Nat.le_of_not_lt hsz)

/-- Writing the uninitialized state. -/
@[inv] theorem setNonceState_none_inv (hP : CtxInv (SystemWrite nx) P) (htop : InstrOnTop P i0) (i v : Nat) :
    Inv (SystemInv P i0) (setNonceState i { version := v, data := none }) :=
  Inv.of_at fun _ => setNonceState_at hP htop i _ fun _ _ _ => Or.inl rfl

/-- Writing a current state whose nonce is the durable nonce of the newest
blockhash. -/
@[inv] theorem setNonceState_next_inv (hP : CtxInv (SystemWrite nx) P) (htop : InstrOnTop P i0) (i : Nat) (auth : Pubkey)
    (bh : ByteArray) (lps : Nat) (hnx : nx = durableNonce bh) :
    Inv (SystemInv P i0) (setNonceState i { version := 1, data := some (auth, durableNonce bh, lps) }) :=
  Inv.of_at fun _ => setNonceState_at hP htop i _ fun _ _ _ =>
    Or.inr (Or.inl ⟨rfl, auth, lps, by rw [hnx]⟩)

/-! What a read returns, pointwise, for the places where a write follows a
check on the same state.  (Calls that only read are stepped over by
`inv_auto` with their `_ro` lemmas.) -/

section
variable {R : TxnCtx × InstrInfo → Prop} {β : Type} {s : TxnCtx × InstrInfo}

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
variable (hP : CtxInv (SystemWrite nx) P) (htop : InstrOnTop P i0)
include hP htop

derive_inv_for (SystemInv P i0) inv txn
derive_inv_for (SystemInv P i0) inv instr
derive_inv_for (SystemInv P i0) inv custom
derive_inv_for (SystemInv P i0) inv keyAt
derive_inv_for (SystemInv P i0) inv acctAt
derive_inv_for (SystemInv P i0) inv requireAccts
derive_inv_for (SystemInv P i0) inv isSigner
derive_inv_for (SystemInv P i0) inv anySigned
derive_inv_for (SystemInv P i0) inv setLamports
derive_inv_for (SystemInv P i0) inv checkedAdd
derive_inv_for (SystemInv P i0) inv checkedSub
derive_inv_for (SystemInv P i0) inv createWithSeed
derive_inv_for (SystemInv P i0) inv verifySeedAddress
derive_inv_for (SystemInv P i0) inv transferVerified
derive_inv_for (SystemInv P i0) inv transfer


/-- Allocation gives data to an account that has none. -/
@[inv] theorem allocate_inv (i space : Nat) (authority : Pubkey) :
    Inv (SystemInv P i0) (allocate i space authority) := by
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

derive_inv_for (SystemInv P i0) inv assign
derive_inv_for (SystemInv P i0) inv allocateAndAssign
derive_inv_for (SystemInv P i0) inv createAccount
derive_inv_for (SystemInv P i0) inv requireKey
derive_inv_for (SystemInv P i0) inv requireRecentBlockhashes
derive_inv_for (SystemInv P i0) inv requireRent
derive_inv_for (SystemInv P i0) inv decodeNonce
derive_inv_for (SystemInv P i0) inv withdrawNonce

/-- Changing the authority keeps the stored nonce. -/
@[inv] theorem authorizeNonce_inv (authority : Pubkey) : Inv (SystemInv P i0) (authorizeNonce authority) := by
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
@[inv] theorem upgradeNonce_inv : Inv (SystemInv P i0) upgradeNonce := by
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
variable (hP : CtxInv (SystemWrite nx) P) (htop : InstrOnTop P i0) (env : Env)
  (hnx : nx = durableNonce env.lastBlockhash.1)
include hP htop hnx

/-- Writing a current state whose nonce is the durable nonce of the newest
blockhash, as the instructions name it. -/
@[inv] theorem setNonceState_last_inv (i : Nat) (auth : Pubkey) {bh : ByteArray} {lps : Nat}
    (he : env.lastBlockhash = (bh, lps)) :
    Inv (SystemInv P i0) (setNonceState i { version := 1, data := some (auth, durableNonce bh, lps) }) :=
  setNonceState_next_inv hP htop i auth bh lps (by rw [hnx, he])

@[inv] theorem advanceNonce_inv : Inv (SystemInv P i0) (advanceNonce env) := by
  unfold advanceNonce
  inv_auto

@[inv] theorem initializeNonce_inv (authority : Pubkey) :
    Inv (SystemInv P i0) (initializeNonce env authority) := by
  unfold initializeNonce
  inv_auto

/-- The system program keeps `P`. -/
theorem execute_inv (data : ByteArray) : Inv (SystemInv P i0) (execute env data) := by
  unfold execute
  inv_auto

end

end System
end Svm
