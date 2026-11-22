import Svm.Proof.Exec.Context
import Svm.Spec.Program.Native

/-!
# The native program steps keep account-table properties

The steps the vote program and the upgradeable loader share
(`Svm/Spec/Program/Native.lean`) keep every `CtxInv` property, so each
program's proof only covers its own steps.
-/

namespace Svm

instance instTxnOfNativeSt : TxnOf Native.St := ⟨(·.txn)⟩

end Svm

namespace Svm.Native

variable {W : StoreRule} {P : TxnCtx → Prop}

derive_inv gap
derive_inv liftE
derive_inv charge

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

@[inv] theorem upd_setLamports_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i l : Nat) :
    Keeps P (upd (·.setLamports instr i l)) :=
  upd_inv fun _ _ h he => TxnCtx.setLamports_keep hP htop.onTop h he

@[inv] theorem upd_setDataLength_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i n : Nat) :
    Keeps P (upd (·.setDataLength instr i n)) :=
  upd_inv fun _ _ h he => TxnCtx.setDataLength_keep hP htop.onTop htop.notSystem h he

@[inv] theorem upd_setDataFromSlice_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i : Nat)
    (d : ByteArray) : Keeps P (upd (·.setDataFromSlice instr i d)) :=
  upd_inv fun _ _ h he => TxnCtx.setDataFromSlice_keep hP htop.onTop htop.notSystem h he

@[inv] theorem upd_setOwner_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i : Nat) (o : Pubkey) :
    Keeps P (upd (·.setOwner instr i o)) :=
  upd_inv fun _ _ h he => TxnCtx.setOwner_keep hP htop.onTop h he

@[inv] theorem upd_writeDataAt_inv (hP : CtxInv W P) (instr : InstrInfo) (top : Running P instr)
    (i off : Nat) (bytes : ByteArray) : Keeps P (upd (·.writeDataAt instr i off bytes)) :=
  upd_inv fun _ _ h he => TxnCtx.writeDataAt_keep hP top h he

@[inv] theorem upd_setExecutable_inv (hP : CtxInv W P) (instr : InstrInfo) (top : Running P instr)
    (i : Nat) (minBalance : Nat → Nat) : Keeps P (upd (·.setExecutable instr i minBalance true)) :=
  upd_inv fun _ _ h he => TxnCtx.setExecutable_keep hP top.onTop h he

/-- Storing the result of a resize the account operations allowed. -/
@[inv] theorem modify_setDataLength_inv (hP : CtxInv W P) {s : St} {instr : InstrInfo}
    (htop : Running P instr) {i n : Nat} {t : TxnCtx} (he : s.txn.setDataLength instr i n = .ok t) (hs : P s.txn) :
    Keeps P (modify fun st : St => { st with txn := t } : M PUnit) := by
  apply Inv.modify
  intro _ _
  exact TxnCtx.setDataLength_keep hP htop.onTop htop.notSystem hs he

derive_inv keyAt
derive_inv acctAt
derive_inv requireAccts

end Svm.Native
