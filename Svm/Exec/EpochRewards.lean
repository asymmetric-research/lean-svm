import Svm.Exec.Specialize
import Svm.Spec.Block

namespace Svm.Exec.EpochRewards
open Svm.Epoch

private abbrev VoteLookup := Pubkey → Option Validator

private def voteIndex (vs : Array Validator) : Weights :=
  vs.zipIdx.foldl (fun (w : Weights) (v, i) => w.insert v.vote.bytes i) {}

private def voteAt (vs : Array Validator) (index : Weights) (k : Pubkey) : Option Validator :=
  (index.get? k.bytes).bind fun i => vs[i]?

private theorem voteAt_eq (vs : Array Validator) : voteAt vs (voteIndex vs) = indexedVotes vs := rfl

/-- Abstract only the three lookups from the spec's reward loop. This keeps
the snapshot choice, commission, rounding, and payout order in one place. -/
private def loop (b : SlotBank) (rewarded total : Nat) (ds : Array Delegation) (es : Array Entry)
    (w : Weights) (vs older oldest : Array Validator) :
    { body : VoteLookup → VoteLookup → VoteLookup → Rewards //
      body (indexedVotes vs) (indexedVotes older) (indexedVotes oldest) =
        Epoch.calculate b rewarded total ds es w vs older oldest } :=
  ⟨_, by
    delta Epoch.calculate
    generalize indexedVotes vs = currentVote, indexedVotes older = olderVote, indexedVotes oldest = oldestVote
    rfl⟩

/-- Pass materialized indices to the loop. A partially applied `indexedVotes`
can compile to a function that rebuilds the index on each delegation. -/
def calculate (b : SlotBank) (rewarded total : Nat) (ds : Array Delegation) (es : Array Entry)
    (w : Weights) (vs older oldest : Array Validator) : Rewards :=
  (loop b rewarded total ds es w vs older oldest).val
    (voteAt vs (voteIndex vs)) (voteAt older (voteIndex older)) (voteAt oldest (voteIndex oldest))

@[csimp] theorem calculate_eq : @Epoch.calculate = @calculate := by
  funext b rewarded total ds es w vs older oldest
  unfold calculate
  simp only [voteAt_eq]
  exact (loop ..).property.symm

-- Both the boundary and a resumed distribution without a saved plan call
-- `calculate`. Compile its callers in dependency order down to block preparation.
compile_for_exec Epoch.rollover as rollover
compile_for_exec Epoch.distribute as distribute
compile_for_exec Epoch.prepare as prepare
compile_for_exec SlotBank.prepareBlock as prepareBlock

end Svm.Exec.EpochRewards
