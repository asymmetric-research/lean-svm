import Svm.Proof.Exec.Context
import Svm.Spec.Program.Vote

/-!
# The vote program keeps account-table properties
-/

namespace Svm

instance instTxnOfVoteSt : TxnOf Vote.St := ⟨(·.txn)⟩

end Svm

namespace Svm.Vote
namespace Dec
end Dec
derive_inv gap
derive_inv liftE
derive_inv charge

variable {W : StoreRule} {P : TxnCtx → Prop}

@[inv] theorem upd_setLamports_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i l : Nat) :
    Keeps P (upd fun t => t.setLamports instr i l) := by
  unfold upd
  apply Inv.bind_get
  intro s hs
  split
  · rename_i t he
    apply Inv.modify
    intro _ _
    exact TxnCtx.setLamports_keep hP htop.onTop hs he
  · exact Inv.throw _

/-- Storing the result of a resize the account operations allowed. -/
@[inv] theorem modify_setDataLength_inv (hP : CtxInv W P) {s : St} {instr : InstrInfo}
    (htop : Running P instr) {i n : Nat} {t : TxnCtx} (he : s.txn.setDataLength instr i n = .ok t) (hs : P s.txn) :
    Keeps P (modify fun st : St => { st with txn := t } : M PUnit) := by
  apply Inv.modify
  intro _ _
  exact TxnCtx.setDataLength_keep hP htop.onTop htop.notSystem hs he

/-- The writes of the vote program that are not account operations (the
vote state and its zeroing) follow a `canDataBeChanged` check on the same
state: from here on the proof is about that state. -/
@[inv] theorem checked_bind {β : Type} (instr : InstrInfo) (i : Nat) {f : Unit → M β}
    (h : ∀ s : St, P s.txn → s.txn.canDataBeChanged instr i = .ok () →
      InvAt (fun s => P (TxnOf.txn s)) s (f ())) :
    Keeps P (get >>= fun s => liftE (s.txn.canDataBeChanged instr i) >>= f) := by
  apply Inv.of_at
  intro s
  apply InvAt.bind_get
  apply InvAt.assume
  intro hs
  cases hc : s.txn.canDataBeChanged instr i with
  | error e => simp only [liftE]; exact InvAt.throw_bind
  | ok u => simp only [liftE]; exact InvAt.pure_bind (h s hs hc)

derive_inv keyAt
derive_inv acctAt
derive_inv requireAccts
derive_inv requireSysvarAcct
derive_inv sysvar
derive_inv signers
derive_inv requireSigned
derive_inv loadState
derive_inv storeState
derive_inv authorize
derive_inv authorizeWithSeed
derive_inv requireSignerAcct
derive_inv beginVote
derive_inv updateTower
derive_inv withdraw
derive_inv process
end Svm.Vote
