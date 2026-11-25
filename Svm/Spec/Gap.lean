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

inductive Completion (ε : Type) where
  | ok (u : Unit)
  | error (e : ε)
  | gap (reason : Gap)
  deriving Repr, DecidableEq

def Completion.ofExcept : Except ε Unit → Completion ε
  | .ok u => .ok u
  | .error e => .error e

theorem Completion.ofExcept_ok {r : Except ε Unit} : ofExcept r = .ok () ↔ r = .ok () := by
  cases r <;> simp [ofExcept]

def Completion.ofHost : Except (Halt ε) Unit → Completion ε
  | .ok u => .ok u
  | .error (.failed e) => .error e
  | .error (.gap g) => .gap g

end Svm
