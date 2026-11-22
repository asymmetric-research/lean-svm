import Svm.Proof.Exec.Native
import Svm.Spec.Program.Vote

/-!
# The vote program keeps account-table properties
-/

namespace Svm.Vote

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
