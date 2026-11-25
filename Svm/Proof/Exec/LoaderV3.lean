import Svm.Proof.Exec.Native
import Svm.Spec.Program.LoaderV3

/-!
# The upgradeable loader keeps account-table properties

Its invocations of the system program go through an invoker, which is
assumed to keep the property.
-/

namespace Svm.LoaderV3

variable {W : StoreRule} {P : TxnCtx → Prop}

/-- `P` of the transaction context in the loader's state. -/
abbrev SystemInv (P : TxnCtx → Prop) : St → Prop := fun s => P (TxnOf.txn s)

derive_inv requireSigner
derive_inv requireDistinct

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
