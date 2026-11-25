import Svm.Proof.AccountRules
import Svm.Proof.Lib.StateLogic
import Svm.Spec.Runtime.Invoke

/-!
# The account rules, as properties of execution

What the runtime guarantees about the stores into a transaction's account
table, phrased so that a property of the transaction context can be shown
to survive executing any instruction (`Svm/Proof/Exec/Executor.lean`).

* `AllowedStore t idx a`: storing `a` at `idx` of `t` is allowed by the
  account rules: it changes neither the data nor the owner and takes no
  lamports; or the running program owns the account (and changes the owner
  only on zeroed data); or it is the instructions sysvar, which the runtime
  updates.
* `SystemStore W P t idx a`: a store by the system program that changes
  an account's data satisfies the rule `W`.  The system program's code is
  known, so its stores can be described exactly
  (`Svm/Proof/Exec/System.lean`); this only applies under a `SystemPinned`
  property, which ensures that the system program's key runs the builtin.
* `CtxInv W P`: `P` survives every allowed store (with `W` for the system
  program's) and every change that leaves the accounts, the keys and the
  instruction stack alone.  The proofs about programs show `Keeps P m` for
  every such `P`.  `AccountInv W G` is the same for a property of the
  accounts and keys alone, which is how theorems about whole transactions
  are stated.
* `Running P instr`: what code other than the system program's knows,
  as long as `P` holds, of the instruction it executes: it is on top of the
  stack, and the running program is not the system program.

Changing the executable flag requires a writable borrow by the owner.
-/

namespace Svm

/-- The key of the program whose instruction is on top of the instruction
stack: the running program. -/
def TxnCtx.running (t : TxnCtx) : Option Pubkey :=
  t.stack.head?.bind fun f => t.keys[f.instr.programIdx]?

/-- What the owner of an account may store: the owner stays, or it changes
on data that is all zero and stays. -/
def OwnerRule (cur a : Account) : Prop :=
  a.owner = cur.owner ∨ (a.data = cur.data ∧ cur.data.data.any (· ≠ 0) = false)

/-- The only flag-changing store is the loader enabling an account, through
a writable reference in the actual top frame, without changing other fields. -/
def ExecutableRule (t : TxnCtx) (idx : Nat) (cur a : Account) : Prop :=
  a.executable = cur.executable ∨
    (a = {cur with executable := true} ∧ t.running = some cur.owner ∧
      ∃ f i, t.stack.head? = some f ∧ t.instrAcct? f.instr i = some (idx, cur) ∧ TxnCtx.isWritableIdx f.instr i = true)

/-- Storing `a` at `idx` is allowed by the account rules. -/
def AllowedStore (t : TxnCtx) (idx : Nat) (a : Account) : Prop :=
  ∀ cur, t.accounts[idx]? = some cur →
    ExecutableRule t idx cur a ∧ ((a.data = cur.data ∧ a.owner = cur.owner ∧ cur.lamports ≤ a.lamports) ∨
      (t.running = some cur.owner ∧ OwnerRule cur a) ∨
      t.keys[idx]? = some Pubkey.sysvarInstructions)

/-- The account of the system program, where the transaction names it, is
owned by the native loader: its key is then run as the builtin, never as
sBPF code. -/
def SystemNative (t : TxnCtx) : Prop :=
  ∀ (i : Nat) (prog : Account), t.keys[i]? = some Pubkey.systemProgram → t.accounts[i]? = some prog →
    prog.owner = Pubkey.nativeLoader

/-- The keys are `K` and the system program is native. -/
structure PinnedSystem (K : Array Pubkey) (t : TxnCtx) : Prop where
  keys : t.keys = K
  native : SystemNative t

/-- `P` fixes the keys and keeps the system program native.  Under such a
`P`, a store made when the system program is running comes from its code. -/
def SystemPinned (P : TxnCtx → Prop) : Prop :=
  ∃ K : Array Pubkey, ∀ t, P t → PinnedSystem K t

/-- A description of stores: the account index and what is stored there. -/
abbrev StoreRule := TxnCtx → Nat → Account → Prop

/-- A store by the system program that changes an account's data
(other than the runtime's update of the instructions sysvar) satisfies
`W`. -/
def SystemStore (W : StoreRule) (P : TxnCtx → Prop) (t : TxnCtx) (idx : Nat) (a : Account) : Prop :=
  SystemPinned P → t.running = some Pubkey.systemProgram →
    t.keys[idx]? ≠ some Pubkey.sysvarInstructions →
    (∃ cur, t.accounts[idx]? = some cur ∧ a.data ≠ cur.data) → W t idx a

/-- A property of a transaction context that survives every store the
account rules allow, and every change that leaves the accounts, the keys
and the instruction stack alone.  Of the system program's stores it need
only survive those that satisfy `W`. -/
structure CtxInv (W : StoreRule) (P : TxnCtx → Prop) : Prop where
  store : ∀ t idx a, AllowedStore t idx a → SystemStore W P t idx a → P t → P (t.setAccount idx a)
  frame : ∀ t t' : TxnCtx, t'.accounts = t.accounts → t'.keys = t.keys → t'.stack = t.stack →
    P t → P t'

/-- A property of the accounts and the keys alone, not of the instruction
stack, with the conditions of `CtxInv`.  What theorems about whole
transactions are stated for (`Svm/Proof/Exec/Txn.lean`). -/
structure AccountInv (W : StoreRule) (G : TxnCtx → Prop) : Prop where
  store : ∀ t idx a, AllowedStore t idx a → SystemStore W G t idx a → G t → G (t.setAccount idx a)
  frame : ∀ t t' : TxnCtx, t'.accounts = t.accounts → t'.keys = t.keys → G t → G t'

/-- `G`, with the instruction stack `S`. -/
def Framed (G : TxnCtx → Prop) (S : List InstrFrame) : TxnCtx → Prop :=
  fun t => G t ∧ t.stack = S

/-- An account property, with a fixed stack, is a `CtxInv` property. -/
theorem AccountInv.framed {W : StoreRule} {G : TxnCtx → Prop} (hG : AccountInv W G)
    (S : List InstrFrame) : CtxInv W (Framed G S) where
  store := fun t idx a hj hc h =>
    ⟨hG.store t idx a hj (fun ⟨K, hK⟩ => hc ⟨K, fun t' ht' => hK t' ht'.1⟩) h.1, h.2⟩
  frame := fun t t' ha hk hs h => ⟨hG.frame t t' ha hk h.1, hs.trans h.2⟩

/-- While `P` holds, `instr` itself is the top instruction. -/
def InstrOnTop (P : TxnCtx → Prop) (instr : InstrInfo) : Prop :=
  ∀ t, P t → t.stack.head?.map (·.instr) = some instr

/-- The running program is not the system program (where that can be
known: under a `SystemPinned` property). -/
def NotSystem (P : TxnCtx → Prop) : Prop :=
  SystemPinned P → ∀ t, P t → t.running ≠ some Pubkey.systemProgram

/-- What code other than the system program's knows, as long as `P` holds, of
the instruction `instr` it executes. -/
structure Running (P : TxnCtx → Prop) (instr : InstrInfo) : Prop where
  onTop : InstrOnTop P instr
  notSystem : NotSystem P

theorem Framed.onTop {G : TxnCtx → Prop} (f : InstrFrame) (S : List InstrFrame) :
    InstrOnTop (Framed G (f :: S)) f.instr := by
  intro t h
  rw [h.2]; rfl

/-- `P` survives storing any account at all (for example: the number of
accounts). -/
def AnyStore (P : TxnCtx → Prop) : Prop := ∀ t idx a, P t → P (t.setAccount idx a)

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

/-! ## The account table -/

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
    (ht : t.stack.head?.map (·.instr) = some instr) :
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
    (ht : t.stack.head?.map (·.instr) = some instr)
    (ho : t.isOwnedByCurrentProgram instr i = true) (h : t.instrAcct? instr i = some (idx, a)) :
    t.running = some a.owner := by
  unfold isOwnedByCurrentProgram at ho
  rw [h] at ho
  cases hk : t.programKey? instr with
  | none => simp [hk] at ho
  | some k =>
    simp only [hk, decide_eq_true_eq] at ho
    rw [running_of_top ht, hk, ho]

/-- The running program is one of the transaction's keys. -/
theorem running_mem {t : TxnCtx} {k : Pubkey} (h : t.running = some k) : k ∈ t.keys := by
  unfold TxnCtx.running at h
  cases hs : t.stack.head? with
  | none => simp [hs] at h
  | some f =>
    simp only [hs, Option.bind_some] at h
    exact Array.mem_of_getElem? h

end TxnCtx

/-! ## Allowed stores -/

namespace AllowedStore

/-- Storing into an account the running program owns. -/
theorem of_owned {t : TxnCtx} {instr : InstrInfo} {i idx : Nat} {a : Account} (b : Account)
    (ht : t.stack.head?.map (·.instr) = some instr)
    (ho : t.isOwnedByCurrentProgram instr i = true) (h : t.instrAcct? instr i = some (idx, a))
    (hb : OwnerRule a b) (flag : ExecutableRule t idx a b := by exact Or.inl rfl) : AllowedStore t idx b := by
  intro cur hcur
  rw [TxnCtx.instrAcct_acc h] at hcur
  cases hcur
  exact ⟨flag, Or.inr (Or.inl ⟨TxnCtx.owned_running ht ho h, hb⟩)⟩

/-- Storing, with the owner unchanged, into an account that
`canDataBeChanged` allowed. -/
theorem of_checked {t : TxnCtx} {instr : InstrInfo} {i idx : Nat} {a : Account} (b : Account)
    (ht : t.stack.head?.map (·.instr) = some instr)
    (hc : t.canDataBeChanged instr i = .ok ()) (h : t.instrAcct? instr i = some (idx, a))
    (hb : b.owner = a.owner) (flag : b.executable = a.executable := by rfl) : AllowedStore t idx b :=
  of_owned b ht (TxnCtx.canDataBeChanged_ok hc).2 h (Or.inl hb) (Or.inl flag)

/-- Storing an account with the same data and owner and no fewer lamports. -/
theorem of_same {t : TxnCtx} {idx : Nat} {a : Account}
    (h : ∀ cur, t.accounts[idx]? = some cur →
      a.data = cur.data ∧ a.owner = cur.owner ∧ cur.lamports ≤ a.lamports)
    (flag : ∀ cur, t.accounts[idx]? = some cur → a.executable = cur.executable) : AllowedStore t idx a :=
  fun cur hc => ⟨Or.inl (flag cur hc), Or.inl (h cur hc)⟩

/-- The runtime's update of the instructions sysvar. -/
theorem of_sysvar {t : TxnCtx} {idx : Nat} {a : Account}
    (h : t.keys[idx]? = some Pubkey.sysvarInstructions)
    (flag : ∀ cur, t.accounts[idx]? = some cur → a.executable = cur.executable) : AllowedStore t idx a :=
  fun cur hc => ⟨Or.inl (flag cur hc), Or.inr (Or.inr h)⟩

end AllowedStore

/-! ## Using `CtxInv` -/

namespace CtxInv
variable {W : StoreRule} {P : TxnCtx → Prop}

/-- A store by code that is not the system program's. -/
theorem store_notSystem (hP : CtxInv W P) (hns : NotSystem P) {t : TxnCtx} {idx : Nat} {a : Account}
    (hj : AllowedStore t idx a) (h : P t) : P (t.setAccount idx a) :=
  hP.store t idx a hj (fun hs hr => absurd hr (hns hs t h)) h

/-- A store that leaves the data alone. -/
theorem store_sameData (hP : CtxInv W P) {t : TxnCtx} {idx : Nat} {a : Account}
    (hj : AllowedStore t idx a) (hd : ∀ cur, t.accounts[idx]? = some cur → a.data = cur.data)
    (h : P t) : P (t.setAccount idx a) :=
  hP.store t idx a hj (fun _ _ _ ⟨cur, hc, hne⟩ => absurd (hd cur hc) hne) h

/-- The runtime's update of the instructions sysvar. -/
theorem store_sysvar (hP : CtxInv W P) {t : TxnCtx} {idx : Nat} {a : Account}
    (hk : t.keys[idx]? = some Pubkey.sysvarInstructions)
    (flag : ∀ cur, t.accounts[idx]? = some cur → a.executable = cur.executable) (h : P t) : P (t.setAccount idx a) :=
  hP.store t idx a (AllowedStore.of_sysvar hk flag) (fun _ _ hne _ => absurd hk hne) h

end CtxInv

/-! ## The system program stays native -/

theorem system_ne_sysvarInstructions : Pubkey.systemProgram ≠ Pubkey.sysvarInstructions := by decide

/-- The system program's account keeps its native owner, as long as the
native loader is not one of the keys: no running program then owns it. -/
theorem PinnedSystem.inv {W : StoreRule} {K : Array Pubkey} (hnat : Pubkey.nativeLoader ∉ K) :
    AccountInv W (PinnedSystem K) where
  frame := fun t t' ha hk h => ⟨hk.trans h.keys, by
    intro i prog hki hacc
    rw [hk] at hki; rw [ha] at hacc
    exact h.native i prog hki hacc⟩
  store := by
    intro t j a hj _ h
    refine ⟨h.keys, ?_⟩
    intro i prog hki hacc
    by_cases hij : i = j
    · subst hij
      obtain ⟨he, cur, hcur⟩ := TxnCtx.setAccount_get_self hacc
      subst he
      have hnatcur := h.native i cur hki hcur
      rcases (hj cur hcur).2 with ⟨_, ho, _⟩ | ⟨hrun, _⟩ | hk
      · rw [ho]; exact hnatcur
      · rw [hnatcur] at hrun
        exact absurd (h.keys ▸ TxnCtx.running_mem hrun) hnat
      · rw [show (t.setAccount i prog).keys = t.keys from rfl] at hki
        rw [hki] at hk
        exact absurd (Option.some.inj hk) system_ne_sysvarInstructions
    · rw [TxnCtx.setAccount_get_ne t a hij] at hacc
      exact h.native i prog hki hacc

end Svm
