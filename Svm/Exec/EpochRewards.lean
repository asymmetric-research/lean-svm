import Svm.Exec.PubkeyMap
import Svm.Exec.CompileForExec
import Svm.Spec.Block

namespace Svm.Exec.EpochRewards

-- Recompile the callers with the proved map builder, including both the
-- boundary and a distribution resumed without a saved plan.
compile_for_exec Svm.PubkeyMap.ofArray as ofArray
compile_for_exec Svm.PubkeyMap.sumBy as sumBy
compile_for_exec Epoch.effectiveWeights as effectiveWeights
compile_for_exec Epoch.readWeights as readWeights
compile_for_exec Epoch.calculate as calculate
compile_for_exec Epoch.payVotes as payVotes
compile_for_exec Epoch.rotateSnapshots as rotateSnapshots
compile_for_exec Epoch.rollover as rollover
compile_for_exec Epoch.distributionPlan as distributionPlan
compile_for_exec Epoch.distribute as distribute
compile_for_exec Epoch.prepare as prepare
compile_for_exec SlotBank.prepareBlock as prepareBlock

end Svm.Exec.EpochRewards
