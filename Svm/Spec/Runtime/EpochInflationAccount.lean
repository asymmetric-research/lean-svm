import Svm.Spec.Bytes

namespace Svm

structure InflationBudget where
  maxReward : Nat
  slotsPerEpoch : Nat
  epoch : Nat

/-- The vote_reward_account PDA has a current budget and optionally the
previous one. Unlike sysvars with spare capacity, its length must be exact. -/
structure EpochInflationAccount where
  current : InflationBudget
  previous : Option InflationBudget

namespace EpochInflationAccount
private def budgetSize := 24
private def read (b : ByteArray) (off : Nat) : InflationBudget :=
  ⟨loadLE b off 8, loadLE b (off+8) 8, loadLE b (off+16) 8⟩
private def write (e : InflationBudget) := Bytes.le 8 e.maxReward ++ Bytes.le 8 e.slotsPerEpoch ++ Bytes.le 8 e.epoch

def decode (b : ByteArray) : Option EpochInflationAccount := do
  guard (b.size ≥ budgetSize+1)
  let previous ← match b.get! budgetSize with
    | 0 => do guard (b.size == budgetSize+1); pure none
    | 1 => do guard (b.size == 2*budgetSize+1); pure (some (read b (budgetSize+1)))
    | _ => none
  return ⟨read b 0, previous⟩

def encode (s : EpochInflationAccount) : ByteArray :=
  match s.previous with
  | none => (write s.current).push 0
  | some e => (write s.current).push 1 ++ write e

def forEpoch (s : EpochInflationAccount) (epoch : Nat) : Option InflationBudget :=
  if s.current.epoch == epoch then some s.current else s.previous.filter (·.epoch == epoch)
end EpochInflationAccount
end Svm
