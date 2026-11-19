import Svm.Examples.PTokenAny.Transfer
import Svm.Examples.PTokenAny.TransferChecked

/-! The any-input transfer models check the source funds before returning
success. Recover that check for the general account walk and both entry
shortcuts, including self-transfers. -/
namespace Svm.Examples.PToken.Any

open Svm.Abi Svm.Examples.Elf.PToken

set_option linter.unusedVariables.analyzeTactics true
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

attribute [local irreducible] transfer transferSlow transferAfterWalk
  transferChecked transferCheckedSlow transferCheckedAfterWalk ownersEnd Multisig.signatures

namespace Transfer

private theorem funded_afterWalk {b : ByteArray} (hw : WellFormed b)
    (hr : (transferAfterWalk b).result = 0) : toMove b ≤ Token.amount b (source b) := by
  have first : ¬ numAccounts b ≤ 2 → account b 0 = 8 := fun h => hw.account_zero (by omega)
  unfold source toMove
  model_blocks transferAfterWalk looking_back 8 (path_condition b)

private theorem funded_slow {b : ByteArray} (hw : WellFormed b) (hr : (transferSlow b).result = 0) :
    toMove b ≤ Token.amount b (source b) := by
  unfold transferSlow at hr
  split at hr
  · exact absurd hr (by simp [Effect.failure])
  · exact funded_afterWalk hw hr

theorem funded : OnSuccess prog Called fun b _ => toMove b ≤ Token.amount b (source b) :=
  onSuccess fun b hc hr => by
    have records := fast3_accounts hc.1
    have slow : (transferSlow b).result = 0 → toMove b ≤ Token.amount b (source b) := funded_slow hc.1
    unfold source toMove at slow ⊢
    model_blocks transfer
    all_goals first | (with_reducible exact slow (by assumption)) | path_condition b

end Transfer

namespace TransferChecked

-- On the four-account shortcut a 355-byte authority puts the amount at
-- offset 42145. The funding guard runs before the authority size check.
private theorem multisig_shortcut_funded (b : ByteArray)
    (size : fieldAt b 31520 8 = 355#64)
    (guard : fieldAt b ((((fieldAt b 31520 8).toNat + 7) % 18446744073709551616 &&& 18446744073709551608) + 41785) 8
      ≤ fieldAt b 160 8) : fieldAt b 42145 8 ≤ fieldAt b 160 8 := by
  rw [size] at guard
  exact guard

private theorem funded_afterWalk {b : ByteArray} (hw : WellFormed b)
    (hr : (transferCheckedAfterWalk b).result = 0) : toMove b ≤ Token.amount b (source b) := by
  have first : ¬ numAccounts b ≤ 3 → account b 0 = 8 := fun h => hw.account_zero (by omega)
  have first' : ¬ numAccounts b < 4 → account b 0 = 8 := fun h => hw.account_zero (by omega)
  unfold source toMove
  model_blocks transferCheckedAfterWalk looking_back 8 (path_condition b)

private theorem funded_slow {b : ByteArray} (hw : WellFormed b) (hr : (transferCheckedSlow b).result = 0) :
    toMove b ≤ Token.amount b (source b) := by
  unfold transferCheckedSlow at hr
  split at hr
  · exact absurd hr (by simp [Effect.failure])
  · exact funded_afterWalk hw hr

attribute [local irreducible] fieldAt Abi.entry Abi.account

theorem funded : OnSuccess prog Called fun b _ => toMove b ≤ Token.amount b (source b) :=
  onSuccess fun b hc hr => by
    have records := fast4_accounts hc.1
    have footer := fast4_entry hc.1
    have slow : (transferCheckedSlow b).result = 0 → toMove b ≤ Token.amount b (source b) :=
      funded_slow hc.1
    unfold source toMove at slow ⊢
    model_blocks transferChecked
    all_goals first
      | (with_reducible apply multisig_shortcut_funded b <;> with_reducible assumption)
      | (with_reducible exact slow (by assumption))
      | path_condition b

end TransferChecked
end Svm.Examples.PToken.Any
