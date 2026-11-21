import Svm.Spec.Gap

namespace Svm.Harness

instance : ToString Gap where
  toString
    | .syscall name => s!"syscall {name}"
    | .epochStake => "sol_get_epoch_stake: missing epoch stake data"
    | .voteV5 => "vote state v5"
    | .voteUpdateLocation => "vote UpdateLocation"
    | .genesis => "genesis slot"
    | .newEpoch => "incomplete inputs for epoch rollover"
    | .epochActivation => "incomplete epoch feature accounts"
    | .partitionedRewards => "incomplete inputs for partitioned rewards"
    | .footerClock => "no usable clock for the footer"
    | .footerVoteV5 => "V5 vote state in a footer"
    | .footerLegacyVote => "legacy vote state in a footer"
    | .footerLeader => "no leader for the footer"
    | .footerFinalEpoch => "finalization certificate for a slot of an earlier epoch"
    | .footerRewardEpoch => "reward certificate for a slot of an earlier epoch"

end Svm.Harness
