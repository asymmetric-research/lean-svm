import Svm.Proof.Keeps.Syscall

/-!
# Invocations keep account-table properties

The helpers of the invoke syscalls.  The syscalls themselves are in
`Svm/Proof/Keeps/Regions.lean`: they use the caller's instruction and the
region table, which are part of the syscall state.
-/

namespace Svm.Sys
variable {nx : ByteArray} {P : TxnCtx → Prop}

/-- After reading the instruction context, the rest may use that the
property holds of its transaction context. -/
@[inv] theorem bind_getCtx {β : Type} {f : InvokeCtx → SysM β} (hf : ∀ c, P c.txn → Keeps P (f c)) :
    Keeps P (getCtx >>= f) := by
  unfold getCtx
  simp only [bind_assoc, pure_bind]
  exact Inv.bind_get fun s hs => hf s.ctx hs

theorem liftTxn_inv {f : TxnCtx → Except InstrError TxnCtx}
    (h : ∀ t t', P t → f t = .ok t' → P t') : Keeps P (liftTxn f) := by
  unfold liftTxn
  apply bind_getCtx
  intro c hc
  split
  · rename_i t ht
    unfold modifyCtx
    apply Inv.modify
    intro s _
    exact h c.txn t hc ht
  · exact Inv.throw _

derive_inv pubkeyOf
derive_inv readPubkey
derive_inv loadU64
derive_inv storeU64
derive_inv_plain translateInstruction
derive_inv_plain translateSigners
derive_inv readSerialized
derive_inv writeSerialized
derive_inv zeroSerialized
derive_inv_plain translateCallerAccount
derive_inv_plain translateAccounts
derive_inv updateCallerAccount
derive_inv updateCallerRegion

end Svm.Sys
