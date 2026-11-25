import ProofFunds.FieldRules

/-! Field frames for all successful branches of the six binary-derived models. -/
namespace Svm.Examples.PToken.Any
open Svm.Abi Svm.Examples.Elf.PToken

attribute [local irreducible] ownersEnd
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem MintTo.frame : OnSuccess prog Called FundsInstruction.mintTo.Frame :=
  onSuccess fun b hc hr => by
    intro q w away
    obtain ⟨a, d⟩ := away
    have h0 : ¬ numAccounts b < 3 → account b 0 = 8 := fun h => hc.1.account_zero (by omega)
    unfold Separate at a d
    model_blocks mintToAfterWalk
    all_goals simp (disch := omega) only [fieldAt_setFieldAt_ne]

theorem MintToChecked.frame : OnSuccess prog Called FundsInstruction.mintToChecked.Frame :=
  onSuccess fun b hc hr => by
    intro q w away
    obtain ⟨a, d⟩ := away
    have h0 : ¬ numAccounts b < 3 → account b 0 = 8 := fun h => hc.1.account_zero (by omega)
    unfold Separate at a d
    model_blocks mintToCheckedAfterWalk
    all_goals simp (disch := omega) only [fieldAt_setFieldAt_ne]

theorem Burn.frame : OnSuccess prog Called FundsInstruction.burn.Frame :=
  onSuccess fun b hc hr => by
    intro q w away
    obtain ⟨bal, supply, tag, allowance⟩ := away
    have h0 : ¬ numAccounts b < 3 → account b 0 = 8 := fun h => hc.1.account_zero (by omega)
    unfold Separate at bal supply tag allowance
    model_blocks burnAfterWalk
    all_goals try rw [ownersEnd_output (by with_reducible assumption)]
    all_goals simp (disch := omega) only [fieldAt_setFieldAt_ne]

theorem BurnChecked.frame : OnSuccess prog Called FundsInstruction.burnChecked.Frame :=
  onSuccess fun b hc hr => by
    intro q w away
    obtain ⟨bal, supply, tag, allowance⟩ := away
    have h0 : ¬ numAccounts b < 3 → account b 0 = 8 := fun h => hc.1.account_zero (by omega)
    unfold Separate at bal supply tag allowance
    model_blocks burnCheckedAfterWalk
    all_goals try rw [ownersEnd_output (by with_reducible assumption)]
    all_goals simp (disch := omega) only [fieldAt_setFieldAt_ne]

private theorem transfer_walk_frame {b : ByteArray} (hw : WellFormed b) (hr : (transferAfterWalk b).result = 0) :
    FundsInstruction.transfer.Frame b (transferAfterWalk b).output := by
  intro q w away
  obtain ⟨src, dst, ls, ld, tag, allowance⟩ := away
  have h0 : ¬ numAccounts b ≤ 2 → account b 0 = 8 := fun h => hw.account_zero (by omega)
  unfold Separate at src dst ls ld tag allowance
  model_blocks transferAfterWalk
  all_goals try rw [ownersEnd_output (by with_reducible assumption)]
  all_goals simp (disch := first | assumption | omega) only [fieldAt_setFieldAt_ne]

private theorem transfer_slow_frame {b : ByteArray} (hw : WellFormed b) (ok : (transferSlow b).result = 0) :
    FundsInstruction.transfer.Frame b (transferSlow b).output := by
  unfold transferSlow at ok ⊢
  by_cases empty : fieldAt b (entry b (numAccounts b)) 8 = 0#64
  · rw [ite_eq_left empty] at ok
    exact absurd ok (by simp [Effect.failure])
  · rw [ite_eq_right empty] at ok ⊢
    exact transfer_walk_frame hw ok

attribute [local irreducible] transferSlow in
theorem Transfer.frame : OnSuccess prog Called FundsInstruction.transfer.Frame :=
  onSuccess fun b hc hr => by
    intro q w away
    have hslow (ok : (transferSlow b).result = 0) := transfer_slow_frame hc.1 ok q w away
    have fast := fast3_accounts hc.1
    obtain ⟨src, dst, ls, ld, tag, allowance⟩ := away
    unfold Separate at src dst ls ld tag allowance
    model_blocks transfer
    all_goals first
      | (with_reducible exact hslow (by assumption))
      | (simp (disch := omega) only [fieldAt_setFieldAt_ne]; done)

private theorem transferChecked_walk_frame {b : ByteArray} (hw : WellFormed b) (hr : (transferCheckedAfterWalk b).result = 0) :
    FundsInstruction.transferChecked.Frame b (transferCheckedAfterWalk b).output := by
  intro q w away
  obtain ⟨src, dst, ls, ld, tag, allowance⟩ := away
  have h0 : ¬ numAccounts b ≤ 3 → account b 0 = 8 := fun h => hw.account_zero (by omega)
  unfold Separate at src dst ls ld tag allowance
  model_blocks transferCheckedAfterWalk
  all_goals try rw [ownersEnd_output (by with_reducible assumption)]
  all_goals simp (disch := first | assumption | omega) only [fieldAt_setFieldAt_ne]

private theorem transferChecked_slow_frame {b : ByteArray} (hw : WellFormed b) (ok : (transferCheckedSlow b).result = 0) :
    FundsInstruction.transferChecked.Frame b (transferCheckedSlow b).output := by
  unfold transferCheckedSlow at ok ⊢
  by_cases empty : fieldAt b (entry b (numAccounts b)) 8 = 0#64
  · rw [ite_eq_left empty] at ok
    exact absurd ok (by simp [Effect.failure])
  · rw [ite_eq_right empty] at ok ⊢
    exact transferChecked_walk_frame hw ok

attribute [local irreducible] transferCheckedSlow in
theorem TransferChecked.frame : OnSuccess prog Called FundsInstruction.transferChecked.Frame :=
  onSuccess fun b hc hr => by
    intro q w away
    have hslow (ok : (transferCheckedSlow b).result = 0) := transferChecked_slow_frame hc.1 ok q w away
    have fast := fast4_accounts hc.1
    obtain ⟨src, dst, ls, ld, tag, allowance⟩ := away
    unfold Separate at src dst ls ld tag allowance
    model_blocks transferChecked
    all_goals first
      | (with_reducible exact hslow (by assumption))
      | (simp (disch := omega) only [fieldAt_setFieldAt_ne]; done)

theorem FundsInstruction.framed (op : FundsInstruction) :
    OnSuccess prog (fun b => WellFormed b ∧ tagOf b = op.tag) op.Frame := by
  cases op with
  | transfer => exact Transfer.frame
  | transferChecked => exact TransferChecked.frame
  | mintTo => exact MintTo.frame
  | mintToChecked => exact MintToChecked.frame
  | burn => exact Burn.frame
  | burnChecked => exact BurnChecked.frame

end Svm.Examples.PToken.Any
