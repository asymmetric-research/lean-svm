import Svm.Proof.Exec.Context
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

variable {W : StoreRule} {P : TxnCtx → Prop}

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

@[inv] theorem upd_setDataFromSlice_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i : Nat) (d : ByteArray) :
    Keeps P (upd (·.setDataFromSlice instr i d)) :=
  upd_inv fun _ _ h he => TxnCtx.setDataFromSlice_keep hP htop.onTop htop.notSystem h he

@[inv] theorem upd_setOwner_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i : Nat) (o : Pubkey) :
    Keeps P (upd (·.setOwner instr i o)) :=
  upd_inv fun _ _ h he => TxnCtx.setOwner_keep hP htop.onTop h he

/-- `P` of the transaction context in the loader's state. -/
abbrev SystemInv (P : TxnCtx → Prop) : St → Prop := fun s => P (TxnOf.txn s)

derive_inv keyAt
derive_inv acctAt
derive_inv requireAccts
derive_inv requireSigner
derive_inv requireDistinct

@[inv] theorem upd_writeDataAt_inv (hP : CtxInv W P) (instr : InstrInfo) (top : Running P instr)
    (i off : Nat) (bytes : ByteArray) : Keeps P (upd (·.writeDataAt instr i off bytes)) :=
  upd_inv fun _ _ h he => TxnCtx.writeDataAt_keep hP top h he

@[inv] theorem upd_setExecutable_inv (hP : CtxInv W P) (instr : InstrInfo) (top : Running P instr)
    (i : Nat) (minBalance : Nat → Nat) : Keeps P (upd (·.setExecutable instr i minBalance true)) :=
  upd_inv fun _ _ h he => TxnCtx.setExecutable_keep hP top.onTop h he

derive_inv writeData
derive_inv stateOf
derive_inv requireDataMut
derive_inv setState
derive_inv setLamports
derive_inv checkedAddLamports
derive_inv setDataLength
derive_inv requireSysvarAccount
derive_inv rentOf
derive_inv clockSlot

derive_inv setExecutable

@[inv] theorem invokeSystem_inv : inv_stmt% invokeSystem := by
  intro W P hP instr env data metas signers _ hinv
  unfold invokeSystem
  inv_auto
  -- What is left is the state after the system program returned.
  rename_i s hs _ _ _
  exact hinv _ _ _ (hP.frame s.txn _ rfl rfl rfl hs)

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
