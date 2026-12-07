namespace Svm

/-- Reasons the model cannot decide an execution. None is a runtime error. -/
inductive Gap where
  | syscall (name : String)
  | epochStake
  | voteV5
  | voteUpdateLocation
  | genesis
  | newEpoch
  | epochActivation
  | partitionedRewards
  | footerClock
  | footerVoteV5
  | footerLegacyVote
  | footerLeader
  | footerFinalEpoch
  | footerRewardEpoch
  deriving Repr, DecidableEq

/-- Failure channel for stateful hosts: protocol faults retain their state
and meter; a gap aborts the enclosing evaluation. -/
inductive Halt (ε : Type) where
  | failed (error : ε)
  | gap (reason : Gap)
  deriving Repr, DecidableEq

def Halt.map (f : α → β) : Halt α → Halt β
  | .failed e => .failed (f e)
  | .gap g => .gap g

deriving instance DecidableEq for Except

abbrev Completion (ε : Type) := Except (Halt ε) Unit

namespace Completion

@[match_pattern] abbrev fail (e : ε) : Completion ε := .error (.failed e)
@[match_pattern] abbrev gap (g : Gap) : Completion ε := .error (.gap g)

def ofExcept (r : Except ε Unit) : Completion ε := r.mapError .failed

theorem ofExcept_ok {r : Except ε Unit} : ofExcept r = .ok () ↔ r = .ok () := by
  cases r <;> simp [ofExcept, Except.mapError]

end Completion

end Svm
