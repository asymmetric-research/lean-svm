import Svm.Spec.Codec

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
open Bincode Codec in
def budgetCodec : Codec InflationBudget := record do
  let maxReward ← field (·.maxReward) u64
  let slotsPerEpoch ← field (·.slotsPerEpoch) u64
  let epoch ← field (·.epoch) u64
  return { maxReward, slotsPerEpoch, epoch }

open Bincode Codec in
def codec : Codec EpochInflationAccount := record do
  let current ← field (·.current) budgetCodec
  let previous ← field (·.previous) (option budgetCodec)
  return { current, previous }

def decode (b : ByteArray) : Option EpochInflationAccount := codec.decodeExact b

def encode (s : EpochInflationAccount) : ByteArray := codec.enc s

def forEpoch (s : EpochInflationAccount) (epoch : Nat) : Option InflationBudget :=
  if s.current.epoch == epoch then some s.current else s.previous.filter (·.epoch == epoch)
end EpochInflationAccount
end Svm
