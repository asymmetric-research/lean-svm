import Svm.Proof.Exec.Context
import Svm.Spec.Program.ZkElGamal

namespace Svm.ZkElGamal

theorem writeAll_keeps {W P} (inv : CtxInv W P) (ix : InstrInfo) (top : Running P ix) (cu : Nat)
    (writes : List Write) (t : TxnCtx) (h : P t) : P (writeAll ix cu t writes).txn := by
  induction writes generalizing t with
  | nil => exact h
  | cons w rest ih =>
    unfold writeAll
    split
    · exact h
    · rename_i next applied
      apply ih
      cases w with
      | lamports => exact TxnCtx.setLamports_keep inv top.onTop h applied
      | data => exact TxnCtx.setDataFromSlice_keep inv top.onTop top.notSystem h applied
      | truncate => exact TxnCtx.setDataLength_keep inv top.onTop top.notSystem h applied
      | owner => exact TxnCtx.setOwner_keep inv top.onTop h applied

theorem execute_keeps {W P} (inv : CtxInv W P) (f : FeatureSet) (t : TxnCtx) (ix : InstrInfo)
    (top : Running P ix) (cu : Nat) (h : P t) : P (execute f t ix cu).txn := by
  unfold execute
  simp only [Id.run, pure]
  repeat' split
  all_goals first | exact h | exact writeAll_keeps inv ix top _ _ t h

end Svm.ZkElGamal
