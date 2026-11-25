import ProofFunds.FieldFrame
import ProofFunds.Endpoints

/-! An ordinary token transfer cannot consume the holder's backing lamports.
The binary tests the native option at data offset 109 on its fast and slow paths. -/
namespace Svm.Examples.PToken.Any
open Svm.Abi Svm.Examples.Elf.PToken

attribute [local irreducible] ownersEnd
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem transfer_walk_data {b : ByteArray} (hw : WellFormed b) (hr : (transferAfterWalk b).result = 0) :
    FundsInstruction.TransferDataFrame b (transferAfterWalk b).output 1 := by
  intro plain q w away
  obtain ⟨src, dst, tag, allowance⟩ := away
  have h0 : ¬ numAccounts b ≤ 2 → account b 0 = 8 := fun h => hw.account_zero (by omega)
  unfold Separate at src dst tag allowance
  change fieldAt b (account b 0 + 197) 1 = 0 at plain
  model_blocks transferAfterWalk
  all_goals try rw [ownersEnd_output (by with_reducible assumption)]
  all_goals try simp (disch := first | assumption | omega) only [fieldAt_setFieldAt_ne]
  all_goals
    have gap := FundsInstruction.nativeFlag_gap hw (dest := 1) (by omega)
    have clear : fieldAt b 205 1 = 0#64 := by
      first | exact plain | (rw [hw.account_zero (by omega)] at plain; exact plain)
    simp (disch := first | assumption | omega) only [fieldAt_setFieldAt_ne, clear] at *
    exact absurd (by assumption : 0#64 = 1#64) (by decide)

private theorem transfer_slow_data {b : ByteArray} (hw : WellFormed b) (ok : (transferSlow b).result = 0) :
    FundsInstruction.TransferDataFrame b (transferSlow b).output 1 := by
  unfold transferSlow at ok ⊢
  by_cases empty : fieldAt b (entry b (numAccounts b)) 8 = 0#64
  · rw [ite_eq_left empty] at ok
    exact absurd ok (by simp [Effect.failure])
  · rw [ite_eq_right empty] at ok ⊢
    exact transfer_walk_data hw ok

attribute [local irreducible] transferSlow in
theorem Transfer.dataFrame : OnSuccess prog Called (fun b out => FundsInstruction.TransferDataFrame b out 1) :=
  onSuccess fun b hc hr => by
    intro plain q w away
    have hslow (ok : (transferSlow b).result = 0) := transfer_slow_data hc.1 ok plain q w away
    have fast := fast3_accounts hc.1
    obtain ⟨src, dst, tag, allowance⟩ := away
    unfold Separate at src dst tag allowance
    change fieldAt b (account b 0 + 197) 1 = 0 at plain
    model_blocks transfer
    all_goals first
      | (with_reducible exact hslow (by assumption))
      | (simp (disch := omega) only [fieldAt_setFieldAt_ne]; done)

private theorem transferChecked_walk_data {b : ByteArray} (hw : WellFormed b) (hr : (transferCheckedAfterWalk b).result = 0) :
    FundsInstruction.TransferDataFrame b (transferCheckedAfterWalk b).output 2 := by
  intro plain q w away
  obtain ⟨src, dst, tag, allowance⟩ := away
  have h0 : ¬ numAccounts b ≤ 3 → account b 0 = 8 := fun h => hw.account_zero (by omega)
  unfold Separate at src dst tag allowance
  change fieldAt b (account b 0 + 197) 1 = 0 at plain
  model_blocks transferCheckedAfterWalk
  all_goals try rw [ownersEnd_output (by with_reducible assumption)]
  all_goals try simp (disch := first | assumption | omega) only [fieldAt_setFieldAt_ne]
  all_goals
    have clear : fieldAt b 205 1 = 0#64 := by
      first | exact plain | (rw [hw.account_zero (by omega)] at plain; exact plain)
    simp only [clear] at *
    exact absurd (by assumption : 0#64 = 1#64) (by decide)

private theorem transferChecked_slow_data {b : ByteArray} (hw : WellFormed b) (ok : (transferCheckedSlow b).result = 0) :
    FundsInstruction.TransferDataFrame b (transferCheckedSlow b).output 2 := by
  unfold transferCheckedSlow at ok ⊢
  by_cases empty : fieldAt b (entry b (numAccounts b)) 8 = 0#64
  · rw [ite_eq_left empty] at ok
    exact absurd ok (by simp [Effect.failure])
  · rw [ite_eq_right empty] at ok ⊢
    exact transferChecked_walk_data hw ok

attribute [local irreducible] transferCheckedSlow in
theorem TransferChecked.dataFrame : OnSuccess prog Called (fun b out => FundsInstruction.TransferDataFrame b out 2) :=
  onSuccess fun b hc hr => by
    intro plain q w away
    have hslow (ok : (transferCheckedSlow b).result = 0) := transferChecked_slow_data hc.1 ok plain q w away
    have fast := fast4_accounts hc.1
    obtain ⟨src, dst, tag, allowance⟩ := away
    unfold Separate at src dst tag allowance
    change fieldAt b (account b 0 + 197) 1 = 0 at plain
    model_blocks transferChecked
    all_goals first
      | (with_reducible exact hslow (by assumption))
      | (simp (disch := omega) only [fieldAt_setFieldAt_ne]; done)

/-- Successful data-only operations preserve every account's lamport word. -/
theorem FundsInstruction.data_lamports (op : FundsInstruction) :
    OnSuccess prog (fun b => WellFormed b ∧ tagOf b = op.tag) (fun b out =>
      op.dataOnly b → ∀ j, j < numAccounts b → lamports out (account b j) = lamports b (account b j)) := by
  intro E m n last env start called run zero plain j valid
  have endpoints := op.hasEndpoints E m n last env start called run zero
  have f := op.framed E m n last env start called run zero
  cases op with
  | transfer =>
    exact FundsInstruction.transfer_lamports called.1 endpoints valid
      (Transfer.dataFrame E m n last env start called run zero) plain
  | transferChecked =>
    exact FundsInstruction.transfer_lamports called.1 endpoints valid
      (TransferChecked.dataFrame E m n last env start called run zero) plain
  | mintTo | mintToChecked | burn | burnChecked =>
    exact f.mint_burn_lamports (by constructor <;> intro eq <;> cases eq) called.1 endpoints valid

end Svm.Examples.PToken.Any
