import Svm.Exec.Specialize
import Svm.Spec.Block

namespace Svm.Exec.EpochRewards
open Svm.Epoch

private def voteIndex (vs : Array Validator) : Weights :=
  vs.zipIdx.foldl (fun (w : Weights) (v, i) => w.insert v.vote.bytes i) {}

private def voteAt (vs : Array Validator) (index : Weights) (k : Pubkey) : Option Validator :=
  (index.get? k.bytes).bind fun i => vs[i]?

private theorem voteAt_eq (vs : Array Validator) : voteAt vs (voteIndex vs) = indexedVotes vs := rfl

/-- Pass materialized indices to the loop. A partially applied `indexedVotes`
can compile to a function that rebuilds the index on each delegation. -/
def calculate (bank : SlotBank) (rewarded total : Nat) (stakes : Array Delegation) (stakeHistory : Array Entry)
    (weights : Weights) (current older oldest : Array Validator) : Rewards :=
  Epoch.calculateWithVotes bank rewarded total stakes stakeHistory weights
    (voteAt current (voteIndex current)) (voteAt older (voteIndex older)) (voteAt oldest (voteIndex oldest))

@[csimp] theorem calculate_eq : @Epoch.calculate = @calculate := by
  funext bank rewarded total stakes stakeHistory weights current older oldest
  simp only [Epoch.calculate, calculate, voteAt_eq]

-- Both the boundary and a resumed distribution without a saved plan call
-- `calculate`. Compile its callers in dependency order down to block preparation.
compile_for_exec Epoch.rollover as rollover
compile_for_exec Epoch.distribute as distribute
compile_for_exec Epoch.prepare as prepare
compile_for_exec SlotBank.prepareBlock as prepareBlock

end Svm.Exec.EpochRewards
