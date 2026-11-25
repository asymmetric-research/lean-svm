import ProofFunds.FieldRules

/-! Successful handlers received the participating arguments. This count
includes zero-amount paths, which can return before reading a destination. -/
namespace Svm.Examples.PToken.Any
open Svm.Abi Svm.Examples.Elf.PToken

def FundsInstruction.HasEndpoints (op : FundsInstruction) (b : ByteArray) : Prop :=
  op.lastEndpoint < numAccounts b

attribute [local irreducible] ownersEnd
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

local macro "endpoint_case" b:ident : tactic => `(tactic|
  (first | omega | path_condition $b | with_reducible rfl))

theorem MintTo.endpoints : OnSuccess prog Called fun b _ => FundsInstruction.mintTo.HasEndpoints b :=
  onSuccess fun b hc hr => by
    have h0 : ¬ numAccounts b < 3 → account b 0 = 8 := fun h => hc.1.account_zero (by omega)
    simp only [FundsInstruction.HasEndpoints, FundsInstruction.lastEndpoint]
    model_blocks mintToAfterWalk
    all_goals endpoint_case b

theorem MintToChecked.endpoints : OnSuccess prog Called fun b _ => FundsInstruction.mintToChecked.HasEndpoints b :=
  onSuccess fun b hc hr => by
    have h0 : ¬ numAccounts b < 3 → account b 0 = 8 := fun h => hc.1.account_zero (by omega)
    simp only [FundsInstruction.HasEndpoints, FundsInstruction.lastEndpoint]
    model_blocks mintToCheckedAfterWalk
    all_goals endpoint_case b

theorem Burn.endpoints : OnSuccess prog Called fun b _ => FundsInstruction.burn.HasEndpoints b :=
  onSuccess fun b hc hr => by
    have h0 : ¬ numAccounts b < 3 → account b 0 = 8 := fun h => hc.1.account_zero (by omega)
    simp only [FundsInstruction.HasEndpoints, FundsInstruction.lastEndpoint]
    model_blocks burnAfterWalk
    all_goals endpoint_case b

theorem BurnChecked.endpoints : OnSuccess prog Called fun b _ => FundsInstruction.burnChecked.HasEndpoints b :=
  onSuccess fun b hc hr => by
    have h0 : ¬ numAccounts b < 3 → account b 0 = 8 := fun h => hc.1.account_zero (by omega)
    simp only [FundsInstruction.HasEndpoints, FundsInstruction.lastEndpoint]
    model_blocks burnCheckedAfterWalk
    all_goals endpoint_case b

private theorem transfer_walk_endpoints {b : ByteArray} (hw : WellFormed b) (hr : (transferAfterWalk b).result = 0) :
    FundsInstruction.transfer.HasEndpoints b := by
  have h0 : ¬ numAccounts b ≤ 2 → account b 0 = 8 := fun h => hw.account_zero (by omega)
  simp only [FundsInstruction.HasEndpoints, FundsInstruction.lastEndpoint]
  model_blocks transferAfterWalk
  all_goals endpoint_case b

private theorem transfer_slow_endpoints {b : ByteArray} (hw : WellFormed b) (ok : (transferSlow b).result = 0) :
    FundsInstruction.transfer.HasEndpoints b := by
  unfold transferSlow at ok
  by_cases empty : fieldAt b (entry b (numAccounts b)) 8 = 0#64
  · rw [ite_eq_left empty] at ok
    exact absurd ok (by simp [Effect.failure])
  · rw [ite_eq_right empty] at ok
    exact transfer_walk_endpoints hw ok

attribute [local irreducible] transferSlow in
theorem Transfer.endpoints : OnSuccess prog Called fun b _ => FundsInstruction.transfer.HasEndpoints b :=
  onSuccess fun b hc hr => by
    have hslow := @transfer_slow_endpoints b hc.1
    have fast := fast3_accounts hc.1
    simp only [FundsInstruction.HasEndpoints, FundsInstruction.lastEndpoint] at hslow ⊢
    model_blocks transfer
    all_goals first | endpoint_case b | (with_reducible exact hslow (by assumption))

private theorem transferChecked_walk_endpoints {b : ByteArray} (hw : WellFormed b) (hr : (transferCheckedAfterWalk b).result = 0) :
    FundsInstruction.transferChecked.HasEndpoints b := by
  have h0 : ¬ numAccounts b ≤ 3 → account b 0 = 8 := fun h => hw.account_zero (by omega)
  simp only [FundsInstruction.HasEndpoints, FundsInstruction.lastEndpoint]
  model_blocks transferCheckedAfterWalk
  all_goals endpoint_case b

private theorem transferChecked_slow_endpoints {b : ByteArray} (hw : WellFormed b) (ok : (transferCheckedSlow b).result = 0) :
    FundsInstruction.transferChecked.HasEndpoints b := by
  unfold transferCheckedSlow at ok
  by_cases empty : fieldAt b (entry b (numAccounts b)) 8 = 0#64
  · rw [ite_eq_left empty] at ok
    exact absurd ok (by simp [Effect.failure])
  · rw [ite_eq_right empty] at ok
    exact transferChecked_walk_endpoints hw ok

attribute [local irreducible] transferCheckedSlow in
theorem TransferChecked.endpoints : OnSuccess prog Called fun b _ => FundsInstruction.transferChecked.HasEndpoints b :=
  onSuccess fun b hc hr => by
    have hslow := @transferChecked_slow_endpoints b hc.1
    have fast := fast4_accounts hc.1
    simp only [FundsInstruction.HasEndpoints, FundsInstruction.lastEndpoint] at hslow ⊢
    model_blocks transferChecked
    all_goals first | endpoint_case b | (with_reducible exact hslow (by assumption))

theorem FundsInstruction.hasEndpoints (op : FundsInstruction) :
    OnSuccess prog (fun b => WellFormed b ∧ tagOf b = op.tag) (fun b _ => op.HasEndpoints b) := by
  cases op with
  | transfer => exact Transfer.endpoints
  | transferChecked => exact TransferChecked.endpoints
  | mintTo => exact MintTo.endpoints
  | mintToChecked => exact MintToChecked.endpoints
  | burn => exact Burn.endpoints
  | burnChecked => exact BurnChecked.endpoints

end Svm.Examples.PToken.Any
