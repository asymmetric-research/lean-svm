import Svm.Examples.PTokenAny.Transfer
import Svm.Examples.PTokenAny.TransferChecked
import Svm.Examples.PTokenAny.MintTo
import Svm.Examples.PTokenAny.MintToChecked
import Svm.Examples.PTokenAny.Burn
import Svm.Examples.PTokenAny.BurnChecked

/-! These handlers update fields in the serialized buffer. Its length at a
successful exit is the length the serializer gave to the VM. -/
namespace Svm.Examples.PToken.Any
open Svm.Abi Svm.Examples.Elf.PToken

attribute [local irreducible] ownersEnd transferSlow transferCheckedSlow
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedVariables.analyzeTactics true

local macro "size_after_stores" : tactic => `(tactic|
  ((try rw [ownersEnd_output (by with_reducible assumption)]) <;> simp only [size_setFieldAt]))

private theorem transfer_walk_size {b : ByteArray} (hr : (transferAfterWalk b).result = 0) :
    (transferAfterWalk b).output.size = b.size := by
  model_blocks transferAfterWalk (size_after_stores)

private theorem checked_walk_size {b : ByteArray} (hr : (transferCheckedAfterWalk b).result = 0) :
    (transferCheckedAfterWalk b).output.size = b.size := by
  model_blocks transferCheckedAfterWalk (size_after_stores)

theorem Transfer.output_size : OnSuccess prog Called fun b out => out.size = b.size :=
  onSuccess fun b _ hr => by
    have slow (ok : (transferSlow b).result = 0) : (transferSlow b).output.size = b.size := by
      unfold transferSlow at ok ⊢
      by_cases empty : fieldAt b (entry b (numAccounts b)) 8 = 0#64
      · rw [ite_eq_left empty] at ok
        exact absurd ok (by simp [Effect.failure])
      · rw [ite_eq_right empty] at ok ⊢
        exact transfer_walk_size ok
    model_blocks transfer
    all_goals first | (with_reducible exact slow (by assumption)) | size_after_stores

theorem TransferChecked.output_size : OnSuccess prog Called fun b out => out.size = b.size :=
  onSuccess fun b _ hr => by
    have slow (ok : (transferCheckedSlow b).result = 0) : (transferCheckedSlow b).output.size = b.size := by
      unfold transferCheckedSlow at ok ⊢
      by_cases empty : fieldAt b (entry b (numAccounts b)) 8 = 0#64
      · rw [ite_eq_left empty] at ok
        exact absurd ok (by simp [Effect.failure])
      · rw [ite_eq_right empty] at ok ⊢
        exact checked_walk_size ok
    model_blocks transferChecked
    all_goals first | (with_reducible exact slow (by assumption)) | size_after_stores

theorem MintTo.output_size : OnSuccess prog Called fun b out => out.size = b.size :=
  onSuccess fun b _ hr => by model_blocks mintToAfterWalk (size_after_stores)

theorem MintToChecked.output_size : OnSuccess prog Called fun b out => out.size = b.size :=
  onSuccess fun b _ hr => by model_blocks mintToCheckedAfterWalk (size_after_stores)

theorem Burn.output_size : OnSuccess prog Called fun b out => out.size = b.size :=
  onSuccess fun b _ hr => by model_blocks burnAfterWalk (size_after_stores)

theorem BurnChecked.output_size : OnSuccess prog Called fun b out => out.size = b.size :=
  onSuccess fun b _ hr => by model_blocks burnCheckedAfterWalk (size_after_stores)

end Svm.Examples.PToken.Any
