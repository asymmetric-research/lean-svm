import Svm.Proof.Keeps.Context
import Svm.Spec.Program.LoaderV3

/-!
# The upgradeable loader keeps account-table properties

Its invocations of the system program go through an invoker, which is
assumed to keep the property.
-/

namespace Svm

instance instTxnOfLoaderSt : TxnOf LoaderV3.St := ⟨(·.txn)⟩

end Svm

namespace Svm.LoaderV3

variable {nx : ByteArray} {P : TxnCtx → Prop}

theorem upd_inv {f : TxnCtx → Except InstrError TxnCtx}
    (h : ∀ t t', P t → f t = .ok t' → P t') : Keeps P (upd f) := by
  unfold upd
  apply Inv.bind_get
  intro s hs
  split
  · rename_i t he
    apply Inv.modify
    intro _ _
    exact h s.txn t hs he
  · exact Inv.throw _

@[inv] theorem upd_setLamports_inv (hP : AcctInv nx P) (instr : InstrInfo) (htop : OnTop P instr) (i l : Nat) :
    Keeps P (upd (·.setLamports instr i l)) :=
  upd_inv fun _ _ h he => TxnCtx.setLamports_keep hP htop.top h he

@[inv] theorem upd_setDataLength_inv (hP : AcctInv nx P) (instr : InstrInfo) (htop : OnTop P instr) (i n : Nat) :
    Keeps P (upd (·.setDataLength instr i n)) :=
  upd_inv fun _ _ h he => TxnCtx.setDataLength_keep hP htop.top htop.notSys h he

@[inv] theorem upd_setDataFromSlice_inv (hP : AcctInv nx P) (instr : InstrInfo) (htop : OnTop P instr) (i : Nat) (d : ByteArray) :
    Keeps P (upd (·.setDataFromSlice instr i d)) :=
  upd_inv fun _ _ h he => TxnCtx.setDataFromSlice_keep hP htop.top htop.notSys h he

@[inv] theorem upd_setOwner_inv (hP : AcctInv nx P) (instr : InstrInfo) (htop : OnTop P instr) (i : Nat) (o : Pubkey) :
    Keeps P (upd (·.setOwner instr i o)) :=
  upd_inv fun _ _ h he => TxnCtx.setOwner_keep hP htop.top h he

/-- `P` of the transaction context in the loader's state. -/
abbrev Q (P : TxnCtx → Prop) : St → Prop := fun s => P (TxnOf.txn s)

derive_inv keyAt
derive_inv acctAt
derive_inv requireAccts
derive_inv requireSigner
derive_inv requireDistinct

/-! The writes of the loader that are not account operations (program
bytes, the encoded state, the executable flag) follow a check on the same
state.  From the check to the write the proof is about that state, so the
steps in between are shown not to change it. -/

@[inv] theorem acctAt_bind_at {β : Type} {s : St} (instr : InstrInfo) (i : Nat) {f : Account → M β}
    (h : ∀ a, InvAt (Q P) s (f a)) : InvAt (Q P) s (acctAt instr i >>= f) := by
  unfold acctAt
  simp only [bind_assoc]
  apply InvAt.bind_get
  split
  · exact InvAt.pure_bind (h _)
  · exact InvAt.throw_bind

@[inv] theorem requireDistinct_bind_at {β : Type} {s : St} (instr : InstrInfo) (i j : Nat)
    {f : Unit → M β} (h : InvAt (Q P) s (f ())) :
    InvAt (Q P) s (requireDistinct instr i j >>= f) := by
  unfold requireDistinct
  split
  · exact InvAt.throw_bind
  · exact InvAt.pure_bind h

/-- After `requireDataMut` the proof is about the state it checked. -/
@[inv] theorem requireDataMut_bind {β : Type} (instr : InstrInfo) (i : Nat) {f : Unit → M β}
    (h : ∀ s : St, P s.txn → s.txn.canDataBeChanged instr i = .ok () → InvAt (Q P) s (f ())) :
    Keeps P (requireDataMut instr i >>= f) := by
  apply Inv.of_at
  intro s
  unfold requireDataMut
  simp only [bind_assoc]
  apply InvAt.bind_get
  apply InvAt.assume
  intro hs
  cases hc : s.txn.canDataBeChanged instr i with
  | error e => exact InvAt.throw_bind
  | ok u => exact InvAt.pure_bind (h s hs hc)

/-- Writing data into the account that was just checked. -/
@[inv] theorem writeData_at (hP : AcctInv nx P) {s : St} {instr : InstrInfo} (htop : OnTop P instr)
    {i : Nat} (off : Nat) (bytes : ByteArray) (hc : s.txn.canDataBeChanged instr i = .ok ()) :
    InvAt (Q P) s (writeData instr i off bytes) := by
  unfold writeData
  apply InvAt.bind_get
  split
  · rename_i idx a ha
    apply InvAt.modify
    intro hs
    exact hP.setNS htop.notSys (TxnCtx.just_checked _ (htop.top _ hs) hc ha rfl) hs
  · exact InvAt.throw _

derive_inv stateOf
derive_inv requireDataMut
derive_inv setState
derive_inv setLamports
derive_inv checkedAddLamports
derive_inv setDataLength
derive_inv requireSysvarAccount
derive_inv rentOf
derive_inv clockSlot

@[inv] theorem rentOf_bind_at {β : Type} {s : St} (env : Env) {f : ByteArray → M β}
    (h : ∀ a, InvAt (Q P) s (f a)) : InvAt (Q P) s (rentOf env >>= f) := by
  unfold rentOf
  split
  · exact InvAt.pure_bind (h _)
  · exact InvAt.throw_bind

/-- The executable flag is set on an account the loader owns. -/
@[inv] theorem setExecutable_inv (hP : AcctInv nx P) (instr : InstrInfo) (env : Env) (i : Nat)
    (htop : OnTop P instr) :
    Keeps P (setExecutable instr env i) := by
  unfold setExecutable
  apply Inv.of_at
  intro s
  inv_auto
  rename_i idx a ha _ _ hown _ hs
  have ho : s.txn.isOwnedByCurrentProgram instr i = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hown
    exact hown.1
  exact hP.setSame (TxnCtx.just_owned _ (htop.top _ hs) ho ha (Or.inl rfl))
    (fun cur hc => by rw [TxnCtx.instrAcct_acc ha] at hc; cases hc; rfl) hs


@[inv] theorem invokeSystem_inv : inv_stmt% invokeSystem := by
  intro nx P hP instr env data metas signers _ hinv
  unfold invokeSystem
  inv_auto
  -- What is left is the state after the system program returned.
  rename_i s hs _ _ _
  exact hinv _ _ _ (hP.other s.txn _ rfl rfl rfl hs)

derive_inv deployProgram
derive_inv checkBuffer
derive_inv initializeBuffer
derive_inv write
derive_inv deployWithMaxDataLen
derive_inv upgrade
derive_inv setAuthority
derive_inv setAuthorityChecked
derive_inv closeAccount
derive_inv close
derive_inv extendProgram
derive_inv process
end Svm.LoaderV3
