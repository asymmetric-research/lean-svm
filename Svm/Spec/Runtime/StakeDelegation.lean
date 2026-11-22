import Svm.Spec.Runtime.Pubkey
import Svm.Spec.Bytes

namespace Svm

/-- Fields of StakeStateV2::Stake used by reward calculation. The metadata,
warmup rate, flags and any trailing account bytes are preserved on payout. -/
structure StakeDelegation where
  vote : Pubkey
  amount : Nat
  activation : Nat
  deactivation : Nat
  observed : Nat

namespace StakeDelegation
private def voterOffset := 124
private def amountOffset := voterOffset + 32
private def activationOffset := amountOffset + 8
private def deactivationOffset := activationOffset + 8
private def observedOffset := deactivationOffset + 16
def minSize := observedOffset + 9

def decode (b : ByteArray) : Option StakeDelegation := do
  guard (b.size ≥ minSize && loadLE b 0 4 == 2)
  let vote ← Pubkey.ofBytes? (b.extract voterOffset amountOffset)
  return ⟨vote, loadLE b amountOffset 8, loadLE b activationOffset 8,
    loadLE b deactivationOffset 8, loadLE b observedOffset 8⟩

def writeReward (b : ByteArray) (amount observed : Nat) (deactivate : Option Nat) : ByteArray :=
  let b := storeLE (storeLE b amountOffset amount 8) observedOffset observed 8
  match deactivate with
  | some epoch => storeLE b deactivationOffset epoch 8
  | none => b
end StakeDelegation
end Svm
