import Svm.Proof.AccountRules
import Svm.Proof.InvAttr
import Svm.Spec.Runtime.Invoke
import Svm.Spec.Program.System
import Svm.Proof.Lib.Bytes

/-!
# Invariants of stateful programs

The executor's programs (builtins, syscalls, deserialization) run in
`ExceptT ε (StateM σ)`.  `Inv P m` says that `m` keeps the property `P` of
the state, on success and on failure.  The lemmas here follow the shape of
`do` blocks, and `inv_auto` applies them, so that a statement of the form
"this program keeps `P`" is proved by naming what its primitive steps do.
-/

namespace Svm

/-- `m` keeps the property `P` of the state, whether it succeeds or fails. -/
structure Inv {σ ε α : Type} (P : σ → Prop) (m : ExceptT ε (StateM σ) α) : Prop where
  keep : ∀ s, P s → P (m.run.run s).2

namespace Inv
variable {σ ε α β : Type} {P : σ → Prop}

/-- A step that does not change the state. -/
theorem same {m : ExceptT ε (StateM σ) α} (h : ∀ s, (m.run.run s).2 = s) : Inv P m :=
  ⟨fun s hs => by rw [h s]; exact hs⟩

/-- The state a run of `m` ended in has the property. -/
theorem keep_of_eq {m : ExceptT ε (StateM σ) α} (hm : Inv P m) {s s' : σ} {r : Except ε α}
    (he : m.run.run s = (r, s')) (h : P s) : P s' := by
  have := hm.keep s h
  rw [he] at this; exact this

theorem pure (a : α) : Inv P (Pure.pure a : ExceptT ε (StateM σ) α) := ⟨fun _ h => h⟩

theorem throw (e : ε) : Inv P (throw e : ExceptT ε (StateM σ) α) := ⟨fun _ h => h⟩

theorem get : Inv P (get : ExceptT ε (StateM σ) σ) := ⟨fun _ h => h⟩

theorem bind {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    (hm : Inv P m) (hf : ∀ a, Inv P (f a)) : Inv P (m >>= f) := by
  refine ⟨fun s hs => ?_⟩
  have h1 := hm.keep s hs
  simp only [ExceptT.run_bind, StateT.run_bind] at h1 ⊢
  cases hr : (m.run.run s) with
  | mk r s' =>
    rw [hr] at h1
    simp only [ExceptT.run] at ⊢
    cases r with
    | ok a => exact (hf a).keep s' h1
    | error e => exact h1

theorem map {m : ExceptT ε (StateM σ) α} (f : α → β) (hm : Inv P m) : Inv P (f <$> m) := by
  rw [map_eq_pure_bind]
  exact bind hm fun a => Inv.pure (f a)

theorem tryCatch {m : ExceptT ε (StateM σ) α} {h : ε → ExceptT ε (StateM σ) α}
    (hm : Inv P m) (hh : ∀ e, Inv P (h e)) : Inv P (MonadExcept.tryCatch m h) := by
  refine ⟨fun s hs => ?_⟩
  have h1 := hm.keep s hs
  have e : (MonadExcept.tryCatch m h : ExceptT ε (StateM σ) α).run.run s =
      match m.run.run s with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => (h e).run.run s' := by
    simp only [MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.run,
      ExceptT.mk, StateT.run]
    have hb : ∀ (x : StateM σ (Except ε α)) (k : Except ε α → StateM σ (Except ε α)) (s : σ),
        (x >>= k) s = k (x s).1 (x s).2 := fun _ _ _ => rfl
    rw [hb]
    cases m s with
    | mk r s' => cases r <;> rfl
  rw [e]
  cases hr : (m.run.run s) with
  | mk r s' =>
    rw [hr] at h1
    cases r with
    | ok a => exact h1
    | error e => exact (hh e).keep s' h1

theorem and {Q : σ → Prop} {m : ExceptT ε (StateM σ) α} (hp : Inv P m) (hq : Inv Q m) :
    Inv (fun s => P s ∧ Q s) m :=
  ⟨fun s h => ⟨hp.keep s h.1, hq.keep s h.2⟩⟩

theorem ite {c : Prop} [Decidable c] {a b : ExceptT ε (StateM σ) α}
    (ha : c → Inv P a) (hb : ¬c → Inv P b) : Inv P (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem forIn_list {γ : Type} (xs : List γ) (init : β)
    (f : γ → β → ExceptT ε (StateM σ) (ForInStep β))
    (hf : ∀ x b, Inv P (f x b)) : Inv P (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact Inv.pure init
  | cons x rest ih =>
    rw [List.forIn_cons]
    apply bind (hf x init)
    intro r
    cases r with
    | done b => exact Inv.pure b
    | yield b => exact ih b

theorem forIn_range (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → ExceptT ε (StateM σ) (ForInStep β))
    (hf : ∀ x b, Inv P (f x b)) : Inv P (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list _ _ _ hf

theorem forIn_array {γ : Type} (xs : Array γ) (init : β)
    (f : γ → β → ExceptT ε (StateM σ) (ForInStep β))
    (hf : ∀ x b, Inv P (f x b)) : Inv P (forIn xs init f) := by
  rw [← Array.forIn_toList]
  exact forIn_list _ _ _ hf

end Inv

namespace Inv
variable {σ ε α : Type} {P : σ → Prop}

/-- After reading the state, the rest may use that the property holds of
what was read. -/
theorem bind_get {β : Type} {f : σ → ExceptT ε (StateM σ) β} (hf : ∀ s, P s → Inv P (f s)) :
    Inv P ((MonadState.get : ExceptT ε (StateM σ) σ) >>= f) :=
  ⟨fun s hs => (hf s hs).keep s hs⟩

/-- Reading the state under a conjunction: both parts are known of what
was read. -/
theorem bind_get_and {β : Type} {A B : σ → Prop} {f : σ → ExceptT ε (StateM σ) β}
    (hf : ∀ s, A s → B s → Inv (fun s => A s ∧ B s) (f s)) :
    Inv (fun s => A s ∧ B s) ((MonadState.get : ExceptT ε (StateM σ) σ) >>= f) :=
  ⟨fun s hs => (hf s hs.1 hs.2).keep s hs⟩

theorem set {s : σ} (h : P s) : Inv P (MonadStateOf.set s : ExceptT ε (StateM σ) PUnit) := ⟨fun _ _ => h⟩

theorem modify {f : σ → σ} (h : ∀ s, P s → P (f s)) :
    Inv P (_root_.modify f : ExceptT ε (StateM σ) PUnit) := ⟨fun s hs => h s hs⟩

end Inv

/-- `m` keeps `P` when started in the state `s`.  The pointwise form of
`Inv`, for the places where a write is justified by a check made earlier
on the same state. -/
structure InvAt {σ ε α : Type} (P : σ → Prop) (s : σ) (m : ExceptT ε (StateM σ) α) : Prop where
  keep : P s → P (m.run.run s).2

namespace InvAt
variable {σ ε α β : Type} {P : σ → Prop} {s : σ}

theorem of_inv {m : ExceptT ε (StateM σ) α} (h : Inv P m) : InvAt P s m := ⟨h.keep s⟩

theorem pure (a : α) : InvAt P s (Pure.pure a : ExceptT ε (StateM σ) α) := ⟨fun h => h⟩

theorem throw (e : ε) : InvAt P s (throw e : ExceptT ε (StateM σ) α) := ⟨fun h => h⟩

theorem modify {f : σ → σ} (h : P s → P (f s)) :
    InvAt P s (_root_.modify f : ExceptT ε (StateM σ) PUnit) := ⟨h⟩

/-- What was read is the state itself. -/
theorem bind_get {f : σ → ExceptT ε (StateM σ) β} (h : InvAt P s (f s)) :
    InvAt P s (get >>= f) := ⟨h.keep⟩

theorem pure_bind {a : α} {f : α → ExceptT ε (StateM σ) β} (h : InvAt P s (f a)) :
    InvAt P s (Pure.pure a >>= f) := by
  rw [LawfulMonad.pure_bind]; exact h

theorem throw_bind {e : ε} {f : α → ExceptT ε (StateM σ) β} :
    InvAt P s ((MonadExcept.throw e : ExceptT ε (StateM σ) α) >>= f) := ⟨fun h => h⟩

/-- A step that keeps `P` from this state, followed by one that does from
every state. -/
theorem bind {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    (hm : InvAt P s m) (hf : ∀ a s', InvAt P s' (f a)) : InvAt P s (m >>= f) := by
  refine ⟨fun hs => ?_⟩
  have h1 := hm.keep hs
  simp only [ExceptT.run_bind, StateT.run_bind] at h1 ⊢
  cases hr : (m.run.run s) with
  | mk r s' =>
    rw [hr] at h1
    simp only [ExceptT.run] at ⊢
    cases r with
    | ok a => exact (hf a s').keep h1
    | error e => exact h1

/-- A step that does not change the state, whatever it returns. -/
theorem bind_ro {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    (hro : ∀ s0, Inv (fun s => s = s0) m) (h : ∀ a, InvAt P s (f a)) : InvAt P s (m >>= f) := by
  refine ⟨fun hs => ?_⟩
  have hsame := (hro s).keep s rfl
  simp only [ExceptT.run_bind, StateT.run_bind] at hsame ⊢
  cases hr : (m.run.run s) with
  | mk r s' =>
    rw [hr] at hsame
    simp only at hsame
    subst hsame
    simp only [ExceptT.run] at ⊢
    cases r with
    | ok a => exact (h a).keep hs
    | error e => exact hs

/-- Use that `P` holds of the state. -/
theorem assume {m : ExceptT ε (StateM σ) α} (h : P s → InvAt P s m) : InvAt P s m :=
  ⟨fun hs => (h hs).keep hs⟩

end InvAt

/-- If `m`, started in the state `s`, succeeds, the state it ends in
satisfies `Q`.  For what a successful run establishes, as opposed to what
every run keeps. -/
structure OkAt {σ ε α : Type} (Q : σ → Prop) (s : σ) (m : ExceptT ε (StateM σ) α) : Prop where
  ok : ∀ a s', m.run.run s = (.ok a, s') → Q s'

namespace OkAt
variable {σ ε α β : Type} {Q : σ → Prop} {s : σ}

theorem pure {a : α} (h : Q s) : OkAt Q s (Pure.pure a : ExceptT ε (StateM σ) α) :=
  ⟨fun _ _ e => by cases e; exact h⟩

theorem throw (e : ε) : OkAt Q s (throw e : ExceptT ε (StateM σ) α) :=
  ⟨fun _ _ h => by cases h⟩

theorem modify {f : σ → σ} (h : Q (f s)) :
    OkAt Q s (_root_.modify f : ExceptT ε (StateM σ) PUnit) :=
  ⟨fun _ _ e => by cases e; exact h⟩

theorem mono {Q' : σ → Prop} {m : ExceptT ε (StateM σ) α} (h : OkAt Q s m) (hq : ∀ s', Q s' → Q' s') :
    OkAt Q' s m :=
  ⟨fun a s' e => hq s' (h.ok a s' e)⟩

/-- A step that establishes `R` on success, followed by one that
establishes `Q` from any state with `R`. -/
theorem bind {R : σ → Prop} {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    (hm : OkAt R s m) (hf : ∀ a s', R s' → OkAt Q s' (f a)) : OkAt Q s (m >>= f) := by
  refine ⟨fun b s2 e => ?_⟩
  simp only [ExceptT.run_bind, StateT.run_bind] at e
  cases hr : (m.run.run s) with
  | mk r s' =>
    simp only [ExceptT.run] at hr e
    rw [hr] at e
    cases r with
    | ok a => exact (hf a s' (hm.ok a s' hr)).ok b s2 e
    | error x => cases e

theorem bind_get {f : σ → ExceptT ε (StateM σ) β} (h : OkAt Q s (f s)) : OkAt Q s (get >>= f) :=
  ⟨h.ok⟩

theorem pure_bind {a : α} {f : α → ExceptT ε (StateM σ) β} (h : OkAt Q s (f a)) :
    OkAt Q s (Pure.pure a >>= f) := by
  rw [LawfulMonad.pure_bind]; exact h

theorem throw_bind {e : ε} {f : α → ExceptT ε (StateM σ) β} :
    OkAt Q s ((MonadExcept.throw e : ExceptT ε (StateM σ) α) >>= f) :=
  ⟨fun _ _ h => by cases h⟩

/-- A step that does not change the state. -/
theorem bind_ro {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    (hro : ∀ s0, Inv (fun s => s = s0) m) (h : ∀ a, OkAt Q s (f a)) : OkAt Q s (m >>= f) :=
  bind (R := fun s' => s' = s) ⟨fun _ s' e => by
      have := (hro s).keep s rfl
      rw [e] at this
      exact this⟩
    (fun a s' e => e ▸ h a)

end OkAt

theorem Inv.of_at {σ ε α : Type} {P : σ → Prop} {m : ExceptT ε (StateM σ) α}
    (h : ∀ s, InvAt P s m) : Inv P m := ⟨fun s => (h s).keep⟩

/-- The key of the program whose instruction is on top of the instruction
stack: the running program. -/
def TxnCtx.running (t : TxnCtx) : Option Pubkey :=
  t.stack.head?.bind fun f => t.keys[f.instr.programIdx]?

/-- What the owner of an account may store: the owner stays, or it changes
on data that is all zero and stays. -/
def OwnerRule (cur a : Account) : Prop :=
  a.owner = cur.owner ∨ (a.data = cur.data ∧ cur.data.data.any (· ≠ 0) = false)

/-- A store the account rules allow: it leaves the account's data and
owner alone and takes no lamports from it; or the account is owned by the
running program, and the owner is changed only on zeroed data; or it is
the instructions sysvar, which the runtime itself updates.  (The
executable flag is not covered.) -/
def Just (t : TxnCtx) (idx : Nat) (a : Account) : Prop :=
  ∀ cur, t.accounts[idx]? = some cur →
    (a.data = cur.data ∧ a.owner = cur.owner ∧ cur.lamports ≤ a.lamports) ∨
      (t.running = some cur.owner ∧ OwnerRule cur a) ∨
      t.keys[idx]? = some Pubkey.sysvarInstructions

/-- The account of the system program, where the transaction names it, is
owned by the native loader: its key is then run as the builtin, never as
sBPF code. -/
def SysNat (t : TxnCtx) : Prop :=
  ∀ (i : Nat) (prog : Account), t.keys[i]? = some Pubkey.systemProgram → t.accounts[i]? = some prog →
    prog.owner = Pubkey.nativeLoader

/-- `P` fixes the keys and keeps the system program native.  Under such a
`P`, a store made when the system program is the running program comes
from the system program's code, and the proofs then say what it writes. -/
def Strict (P : TxnCtx → Prop) : Prop :=
  ∃ K : Array Pubkey, ∀ t, P t → t.keys = K ∧ SysNat t

/-- The nonce states the system program writes over the data `cur` of an
account, when `nx` is the durable nonce of the newest blockhash: the
uninitialized state; a current state with the nonce `nx`; the stored state
with another authority; the upgrade of a stored legacy state. -/
def NonceRule (nx : ByteArray) (cur : ByteArray) (st : System.NonceState) : Prop :=
  st.data = none ∨
  (st.version = 1 ∧ ∃ auth lps, st.data = some (auth, nx, lps)) ∨
  (∃ s0 auth nonce lps auth', System.NonceState.decode cur = some s0 ∧
    s0.data = some (auth, nonce, lps) ∧ st = { version := s0.version, data := some (auth', nonce, lps) }) ∨
  (∃ s0 auth nonce lps, System.NonceState.decode cur = some s0 ∧ s0.version = 0 ∧
    s0.data = some (auth, nonce, lps) ∧
    st = { version := 1, data := some (auth, System.durableNonce nonce, lps) })

/-- What the system program stores into an account it owns: the same data;
zeros, if the account had no data; or a nonce state over the start of the
data.  (The instructions sysvar, which the runtime updates, is exempt.) -/
def SysContent (nx : ByteArray) (t : TxnCtx) (idx : Nat) (a : Account) : Prop :=
  ∀ cur, t.accounts[idx]? = some cur →
    a.data = cur.data ∨ t.keys[idx]? = some Pubkey.sysvarInstructions ∨
    (cur.data.size = 0 ∧ a.data.AllZero) ∨
    ∃ st : System.NonceState, st.encode.size ≤ cur.data.size ∧
      a.data = st.encode.copySlice 0 cur.data 0 st.encode.size ∧ NonceRule nx cur.data st

/-- A property of a transaction context that survives every store the
account rules allow (`Just`) and every change that leaves the accounts,
the keys and the instruction stack alone.  If the property is `Strict`, it
need only survive those stores made by the system program that have the
content the system program writes (`SysContent`, with `nx` the durable
nonce of the newest blockhash). -/
structure AcctInv (nx : ByteArray) (P : TxnCtx → Prop) : Prop where
  set : ∀ t idx a, Just t idx a →
    (Strict P → t.running = some Pubkey.systemProgram → SysContent nx t idx a) → P t →
    P (t.setAccount idx a)
  other : ∀ t t' : TxnCtx, t'.accounts = t.accounts → t'.keys = t.keys → t'.stack = t.stack →
    P t → P t'

/-- While `P` holds, the instruction on top of the stack is one of the
program `instr` names: the account operations, which are given `instr`,
then check ownership against the running program. -/
def Top (P : TxnCtx → Prop) (instr : InstrInfo) : Prop :=
  ∀ t, P t → t.stack.head?.map (·.instr.programIdx) = some instr.programIdx

/-- The running program is not the system program (where that can be
known: under a `Strict` property). -/
def NotSys (P : TxnCtx → Prop) : Prop :=
  Strict P → ∀ t, P t → t.running ≠ some Pubkey.systemProgram

/-- What code other than the system program's knows of the instruction it
was given. -/
structure OnTop (P : TxnCtx → Prop) (instr : InstrInfo) : Prop where
  top : Top P instr
  notSys : NotSys P

variable {nx : ByteArray} in
/-- A store by code that is not the system program's. -/
theorem AcctInv.setNS {P : TxnCtx → Prop} (hP : AcctInv nx P) (hns : NotSys P) {t : TxnCtx} {idx : Nat}
    {a : Account} (hj : Just t idx a) (h : P t) : P (t.setAccount idx a) :=
  hP.set t idx a hj (fun hs hr => absurd hr (hns hs t h)) h

variable {nx : ByteArray} in
/-- A store that leaves the data alone. -/
theorem AcctInv.setSame {P : TxnCtx → Prop} (hP : AcctInv nx P) {t : TxnCtx} {idx : Nat} {a : Account}
    (hj : Just t idx a) (hd : ∀ cur, t.accounts[idx]? = some cur → a.data = cur.data) (h : P t) :
    P (t.setAccount idx a) :=
  hP.set t idx a hj (fun _ _ cur hc => Or.inl (hd cur hc)) h

namespace TxnCtx

/-- An instruction account is an entry of the account table. -/
theorem instrAcct_acc {t : TxnCtx} {instr : InstrInfo} {i idx : Nat} {a : Account}
    (h : t.instrAcct? instr i = some (idx, a)) : t.accounts[idx]? = some a := by
  unfold instrAcct? at h
  cases hia : instr.accounts[i]? with
  | none => simp [hia] at h
  | some ia =>
    simp only [hia, Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, hx, rfl, rfl⟩ := h
    exact hx

/-- Storing an account: the entry stored (if the index is in range). -/
theorem setAccount_get_self {t : TxnCtx} {idx : Nat} {a new : Account}
    (h : (t.setAccount idx a).accounts[idx]? = some new) :
    new = a ∧ ∃ cur, t.accounts[idx]? = some cur := by
  have hlt : idx < t.accounts.size := by
    rcases Nat.lt_or_ge idx t.accounts.size with h' | h'
    · exact h'
    · simp [setAccount, h'] at h
  refine ⟨?_, t.accounts[idx], Array.getElem?_eq_getElem hlt⟩
  simpa [setAccount, Array.set!_eq_setIfInBounds, hlt] using h.symm

/-- Storing an account leaves the other entries alone. -/
theorem setAccount_get_ne (t : TxnCtx) {idx j : Nat} (a : Account) (h : j ≠ idx) :
    (t.setAccount idx a).accounts[j]? = t.accounts[j]? := by
  simp only [setAccount, Array.set!_eq_setIfInBounds]
  exact Array.getElem?_setIfInBounds_ne (Ne.symm h)

/-- With `instr`'s program on top of the stack, the running program is the
program `instr` names. -/
theorem running_of_top {t : TxnCtx} {instr : InstrInfo}
    (ht : t.stack.head?.map (·.instr.programIdx) = some instr.programIdx) :
    t.running = t.programKey? instr := by
  unfold running programKey?
  cases hs : t.stack.head? with
  | none => simp [hs] at ht
  | some f =>
    simp only [hs, Option.map_some, Option.some.injEq] at ht
    simp only [Option.bind_some, ht]

/-- The owner of an account that `instr`'s program owns is the running
program, when `instr`'s program is the one on top of the stack. -/
theorem owned_running {t : TxnCtx} {instr : InstrInfo} {i idx : Nat} {a : Account}
    (ht : t.stack.head?.map (·.instr.programIdx) = some instr.programIdx)
    (ho : t.isOwnedByCurrentProgram instr i = true) (h : t.instrAcct? instr i = some (idx, a)) :
    t.running = some a.owner := by
  unfold isOwnedByCurrentProgram at ho
  rw [h] at ho
  cases hk : t.programKey? instr with
  | none => simp [hk] at ho
  | some k =>
    simp only [hk, decide_eq_true_eq] at ho
    unfold programKey? at hk
    unfold running
    cases hs : t.stack.head? with
    | none => simp [hs] at ht
    | some f =>
      simp only [hs, Option.map_some, Option.some.injEq] at ht
      simp only [Option.bind_some, ht, hk, ho]

/-- Storing into an account the running program owns is justified. -/
theorem just_owned {t : TxnCtx} {instr : InstrInfo} {i idx : Nat} {a : Account} (b : Account)
    (ht : t.stack.head?.map (·.instr.programIdx) = some instr.programIdx)
    (ho : t.isOwnedByCurrentProgram instr i = true) (h : t.instrAcct? instr i = some (idx, a))
    (hb : OwnerRule a b) : Just t idx b := by
  intro cur hcur
  rw [instrAcct_acc h] at hcur
  cases hcur
  exact Or.inr (Or.inl ⟨owned_running ht ho h, hb⟩)

/-- Storing into an account that `canDataBeChanged` allowed is justified. -/
theorem just_checked {t : TxnCtx} {instr : InstrInfo} {i idx : Nat} {a : Account} (b : Account)
    (ht : t.stack.head?.map (·.instr.programIdx) = some instr.programIdx)
    (hc : t.canDataBeChanged instr i = .ok ()) (h : t.instrAcct? instr i = some (idx, a))
    (hb : b.owner = a.owner) : Just t idx b :=
  just_owned b ht (canDataBeChanged_ok hc).2 h (Or.inl hb)

end TxnCtx

/-- `P` survives storing any account at all (for example: the number of
accounts). -/
def Free (P : TxnCtx → Prop) : Prop := ∀ t idx a, P t → P (t.setAccount idx a)

/-- The program an instruction invokes keeps `P`. -/
def InvokerKeeps (P : TxnCtx → Prop) (invoke : Invoker) : Prop :=
  ∀ t instr cu, P t → P (invoke t instr cu).txn

/-- Where a program's state holds the transaction context. -/
class TxnOf (σ : Type) where
  txn : σ → TxnCtx

instance : TxnOf TxnCtx := ⟨id⟩
instance : TxnOf (TxnCtx × InstrInfo) := ⟨(·.1)⟩

/-- The program keeps the property `P` of the transaction context. -/
abbrev Keeps {σ ε α : Type} [TxnOf σ] (P : TxnCtx → Prop) (m : ExceptT ε (StateM σ) α) : Prop :=
  Inv (fun s => P (TxnOf.txn s)) m

open Lean Elab Tactic Meta in
/-- Close the goal with a lemma labelled `inv`, and its hypotheses with
assumptions where possible. -/
elab "inv_leaf" : tactic => withMainContext do
  let names ← labelled `inv
  let g ← getMainGoal
  for n in names do
    let s ← saveState
    try
      let e ← mkConstWithFreshMVarLevels n
      let gs ← withReducible (g.apply e)
      let mut rest : List MVarId := []
      for g' in gs do
        if ← g'.isAssigned then continue
        try g'.assumption catch _ => rest := rest ++ [g']
      replaceMainGoal rest
      return
    catch _ => s.restore
  throwError "inv_leaf: no lemma labelled `inv` applies"

open Lean Elab Tactic Meta in
/-- A step on a goal `Inv P (let x := v; b)` (or a beta-redex, which is
reduced).  If `x` is a join point (a
function into the program monad), prove that `v` keeps `P` once and go on
with `x` opaque, knowing only that; `do` blocks use the same join point on
several paths, and substituting it would repeat its proof on each.  Any
other `let` is substituted. -/
elab "inv_let" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  let args := tgt.getAppArgs
  -- `Inv P m` or `InvAt P s m`: the program is the last argument.
  let mi ← if tgt.isAppOf ``Svm.Inv && args.size == 5 then pure 4
    else if (tgt.isAppOf ``Svm.InvAt || tgt.isAppOf ``Svm.OkAt) && args.size == 6 then pure 5
    else throwError "inv_let: not an `Inv` goal"
  let P := args[3]!
  let m := args[mi]!.consumeMData
  if m.isHeadBetaTarget then
    let g' ← g.replaceTargetDefEq (mkAppN tgt.getAppFn (args.set! mi m.headBeta))
    replaceMainGoal [g']
    return
  let .letE n T v b _ := m | throwError "inv_let: no `let`"
  let keeps (k : Expr) : MetaM Expr :=
    forallTelescope T fun xs _ => do mkForallFVars xs (← mkAppM ``Svm.Inv #[P, mkAppN k xs])
  -- In a pointwise goal the join point may depend on the state: substitute.
  let jp? ← if mi == 5 then pure none else try
      let hv ← keeps v
      let rest ← withLocalDeclD n T fun k => do
        withLocalDeclD `hk (← keeps k) fun hk => do
          mkForallFVars #[k, hk] (mkAppN tgt.getAppFn (args.set! mi (b.instantiate1 k)))
      pure (some (hv, rest))
    catch _ => pure none
  match jp? with
  | some (hv, rest) =>
    let g1 ← mkFreshExprSyntheticOpaqueMVar hv
    let g2 ← mkFreshExprSyntheticOpaqueMVar rest
    g.assign (mkApp2 g2 v g1)
    replaceMainGoal [g1.mvarId!, g2.mvarId!]
  | none =>
    let g' ← g.replaceTargetDefEq (mkAppN tgt.getAppFn (args.set! mi (b.instantiate1 v)))
    replaceMainGoal [g']

open Lean Elab Tactic Meta in
/-- Close the goal with a hypothesis about a join point (see `inv_let`). -/
elab "inv_hyp" : tactic => withMainContext do
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isForall && ty.getForallBody.isAppOf ``Svm.Inv do continue
    let s ← saveState
    try
      let gs ← withReducible (g.apply d.toExpr)
      replaceMainGoal gs
      return
    catch _ => s.restore
  throwError "inv_hyp: no hypothesis applies"

open Lean Elab Term Meta in
/-- Builds the statement that a program keeps every account-table property:
`∀ {P} (hP : AcctInv P) args, Keeps P (f args)`, under the assumptions
that the invoker of a loader environment among the arguments keeps `P` and
that an instruction among the arguments is on top of the stack. -/
def invStmt (f : Lean.Syntax) (onTop : Bool) : Lean.Elab.TermElabM Lean.Expr := do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let e ← mkConstWithFreshMVarLevels c
  let ty ← inferType e
  withLocalDecl `nx .implicit (mkConst ``ByteArray) fun nx => do
  withLocalDecl `P .implicit (← mkArrow (mkConst ``Svm.TxnCtx) (mkSort Level.zero)) fun P => do
  withLocalDecl `hP .default (← mkAppM ``Svm.AcctInv #[nx, P]) fun hP => do
  withReducible <| forallTelescopeReducing ty fun xs _ => withDefault do
    let stmt ← try
        mkAppOptM ``Svm.Keeps #[none, none, none, none, some P, some (mkAppN e xs)]
      catch _ => throwError "inv_stmt: not a stateful program"
    -- A program that is given an invoker keeps `P` if the invoker does.
    let mut stmt := stmt
    for x in xs.reverse do
      if (← inferType x).isConstOf `Svm.LoaderV3.Env then
        let h ← mkAppM ``Svm.InvokerKeeps #[P, ← mkAppM `Svm.LoaderV3.Env.invoke #[x]]
        stmt ← mkArrow h stmt
      -- A program that is given its instruction is the one on top of the stack.
      if onTop && (← inferType x).isConstOf ``Svm.InstrInfo then
        stmt ← mkArrow (← mkAppM ``Svm.OnTop #[P, x]) stmt
    mkForallFVars (#[nx, P, hP] ++ xs) stmt

elab "inv_stmt% " f:ident : term => invStmt f true

/-- As `inv_stmt%`, for a program whose instruction arguments are not the
running instruction (an instruction being prepared for an invocation). -/
elab "inv_stmt_plain% " f:ident : term => invStmt f false

/-- Prove `Inv P m` by following the structure of `m`: binds, loops and
case splits, with the given lemmas for its primitive steps. -/
syntax "inv_auto" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| inv_auto) => `(tactic| inv_auto [])
  | `(tactic| inv_auto [$ts,*]) => do
    let user ← ts.getElems.mapM fun t => `(tactic| with_reducible apply $t)
    let pre ← #[`(tactic| intro _), `(tactic| inv_let), `(tactic| inv_leaf)].mapM id
    let mid ← #[`(tactic| with_reducible apply Inv.bind_get_and),
      `(tactic| with_reducible apply Inv.bind_get),
      `(tactic| with_reducible apply Inv.bind), `(tactic| with_reducible apply Inv.map),
      `(tactic| with_reducible apply Inv.tryCatch),
      `(tactic| with_reducible apply Inv.ite), `(tactic| with_reducible apply Inv.forIn_range),
      `(tactic| with_reducible apply Inv.forIn_list), `(tactic| with_reducible apply Inv.forIn_array),
      `(tactic| with_reducible exact Inv.pure _), `(tactic| with_reducible exact Inv.throw _),
      `(tactic| with_reducible exact Inv.get),
      -- Pointwise goals, after a check on the state.
      `(tactic| with_reducible apply InvAt.bind_get), `(tactic| with_reducible exact InvAt.throw_bind),
      `(tactic| with_reducible apply InvAt.pure_bind), `(tactic| with_reducible exact InvAt.throw _),
      `(tactic| with_reducible exact InvAt.pure _), `(tactic| with_reducible apply InvAt.modify),
      `(tactic| with_reducible apply InvAt.bind),
      -- What a successful run establishes.
      `(tactic| with_reducible apply OkAt.bind_get), `(tactic| with_reducible exact OkAt.throw_bind),
      `(tactic| with_reducible apply OkAt.pure_bind), `(tactic| with_reducible exact OkAt.throw _)].mapM id
    let post ← #[`(tactic| assumption),
      `(tactic| inv_hyp), `(tactic| with_reducible rfl),
      `(tactic| with_reducible apply Inv.modify), `(tactic| with_reducible apply Inv.set),
      `(tactic| split), `(tactic| dsimp -zeta only),
      -- A conjunction of properties, at a step known for each separately.
      `(tactic| with_reducible apply Inv.and),
      `(tactic| with_reducible apply InvAt.of_inv)].mapM id
    let alts := pre ++ user ++ mid ++ post
    -- What may be left are stores into an account that a check on the same
    -- state allowed.
    `(tactic| (repeat' (first $[| $alts:tactic]*)
               all_goals try (exact AcctInv.setNS ‹_› (OnTop.notSys ‹_›) (TxnCtx.just_checked _ (OnTop.top ‹_› _ ‹_›) ‹_› ‹_› (by with_reducible rfl)) ‹_›)))

open Lean Elab Term Meta in
/-- The statement that a program keeps a given property of its state:
`∀ args, Inv Q (f args)`. -/
elab "inv_for% " q:term:max f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let e ← mkConstWithFreshMVarLevels c
  let ty ← inferType e
  let Q ← elabTerm q none
  withReducible <| forallTelescopeReducing ty fun xs _ => withDefault do
    let stmt ← try mkAppM ``Svm.Inv #[Q, mkAppN e xs]
      catch _ => throwError "inv_stmt: not a stateful program"
    mkForallFVars xs stmt

/-- State and prove `∀ args, Inv Q (f args)` by `inv_auto`; the theorem is
`<name>_<suffix>` and is labelled `inv`. -/
macro "derive_inv_for " q:term:max sfx:ident f:ident : command => do
  let thm := Lean.mkIdent (Lean.Name.mkSimple
    ("_".intercalate (f.getId.components.map toString) ++ "_" ++ toString sfx.getId))
  `(@[inv] theorem $thm : inv_for% $q $f := by intros; unfold $f; inv_auto)

/-- State and prove that a program keeps every account-table property, by
`inv_auto`; the theorem is `<name>_inv` and is labelled `inv`. -/
macro "derive_inv " f:ident : command => do
  let thm := Lean.mkIdent (Lean.Name.mkSimple ("_".intercalate (f.getId.components.map toString) ++ "_inv"))
  `(@[inv] theorem $thm : inv_stmt% $f := by intros; unfold $f; inv_auto)

/-- As `derive_inv`, with `inv_stmt_plain%`. -/
macro "derive_inv_plain " f:ident : command => do
  let thm := Lean.mkIdent (Lean.Name.mkSimple ("_".intercalate (f.getId.components.map toString) ++ "_inv"))
  `(@[inv] theorem $thm : inv_stmt_plain% $f := by intros; unfold $f; inv_auto)

end Svm
