import Svm.Proof.AccountRules

namespace Svm

/-- An instruction argument resolved against both tables of the same transaction. -/
structure ResolvedAccount (t : TxnCtx) where
  arg : InstrAccount
  key : Pubkey
  account : Account
  keyAt : t.keys[arg.indexInTxn]? = some key
  accountAt : t.accounts[arg.indexInTxn]? = some account

/-- The same transaction keys and the same account values at the positions
visible to an instruction. Unrelated slots can have changed. -/
structure TxnCtx.AgreesOn (before after : TxnCtx) (instr : InstrInfo) : Prop where
  keys : after.keys = before.keys
  slot : ∀ arg ∈ instr.accounts, after.accounts[arg.indexInTxn]? = before.accounts[arg.indexInTxn]?

theorem TxnCtx.AgreesOn.of_tables {before after : TxnCtx} (instr : InstrInfo)
    (keys : after.keys = before.keys) (accounts : after.accounts = before.accounts) : before.AgreesOn after instr :=
  ⟨keys, fun _ _ => accounts ▸ rfl⟩

namespace ResolvedAccount

/-- Look up an instruction argument by its physical transaction slot. The
returned reference carries both lookup equations and retains the argument. -/
def resolve? (t : TxnCtx) (arg : InstrAccount) : Option {r : ResolvedAccount t // r.arg = arg} :=
  match keyAt : t.keys[arg.indexInTxn]?, accountAt : t.accounts[arg.indexInTxn]? with
  | some key, some account => some ⟨⟨arg, key, account, keyAt, accountAt⟩, rfl⟩
  | _, _ => none

/-- Carry a resolved reference through a push or metadata update. No key or
account lookup is assumed for slots outside the instruction. -/
def transport {t t' : TxnCtx} {instr : InstrInfo} (a : ResolvedAccount t)
    (view : t.AgreesOn t' instr) (member : a.arg ∈ instr.accounts) : ResolvedAccount t' :=
  ⟨a.arg, a.key, a.account, view.keys ▸ a.keyAt, (view.slot a.arg member).trans a.accountAt⟩

theorem index_lt {t : TxnCtx} (a : ResolvedAccount t) (limit : t.keys.size ≤ 256) :
    a.arg.indexInTxn < 256 :=
  Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp a.keyAt).choose limit

theorem same_slot {t : TxnCtx} (a b : ResolvedAccount t)
    (same : a.arg.indexInTxn = b.arg.indexInTxn) : a.key = b.key ∧ a.account = b.account := by
  have key := a.keyAt
  have acc := a.accountAt
  rw [same, b.keyAt] at key
  rw [same, b.accountAt] at acc
  exact ⟨(Option.some.inj key).symm, (Option.some.inj acc).symm⟩

theorem index_ne_of_key_ne {t : TxnCtx} (a b : ResolvedAccount t) (keys : a.key ≠ b.key) :
    a.arg.indexInTxn ≠ b.arg.indexInTxn := fun same => keys (a.same_slot b same).1

end ResolvedAccount

namespace TxnCtx

theorem accounts_setAccount (t : TxnCtx) {idx : Nat} {old : Account}
    (slot : t.accounts[idx]? = some old) (v : Account) (j : Nat) :
    (t.setAccount idx v).accounts[j]? = if idx = j then some v else t.accounts[j]? := by
  simp [setAccount, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    (Array.getElem?_eq_some_iff.mp slot).choose]

theorem setAccount_self (t : TxnCtx) {idx : Nat} {old : Account}
    (slot : t.accounts[idx]? = some old) : t.setAccount idx old = t := by
  have h : t.accounts.set! idx old = t.accounts := by
    apply Array.ext_getElem?
    intro j
    change (t.setAccount idx old).accounts[j]? = _
    rw [accounts_setAccount t slot]
    split <;> simp_all
  simp only [setAccount, h]

/-- Observe a successful data write through another instruction position.
Positions that resolve to the same slot see the replacement even when their
instruction indices and privilege flags differ. -/
theorem instrAcct?_after_setDataFromSlice {t t' : TxnCtx} {instr observer : InstrInfo}
    {i j idx : Nat} {a : Account} {arg : InstrAccount} {data : ByteArray}
    (target : t.instrAcct? instr i = some (idx, a))
    (wrote : t.setDataFromSlice instr i data = .ok t') (atPos : observer.accounts[j]? = some arg) :
    t'.instrAcct? observer j = if idx = arg.indexInTxn then some (idx, { a with data })
      else t.instrAcct? observer j := by
  simp only [instrAcct?, atPos, Option.bind_some, setDataFromSlice_accounts target wrote]
  split <;> simp_all

end TxnCtx
end Svm
