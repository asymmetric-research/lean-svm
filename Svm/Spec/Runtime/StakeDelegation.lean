import Svm.Spec.Codec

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

/-- `Meta`: the rent reserve, the staker and withdrawer, and the lockup's
timestamp, epoch and custodian. -/
def metaSize := 8 + 32 + 32 + 8 + 8 + 32

open Bincode Codec in
/-- bincode `StakeStateV2::Stake(Meta, Stake, StakeFlags)`, keeping the
delegation and the credits observed.  Trailing account bytes are allowed. -/
def codec : Codec StakeDelegation := record do
  field (fun _ => ()) (tag u32 2)
  field (fun _ => ()) (skip metaSize)
  let vote ← field (·.vote) key
  let amount ← field (·.amount) u64
  let activation ← field (·.activation) u64
  let deactivation ← field (·.deactivation) u64
  field (fun _ => ()) (skip 8)  -- the unused `f64` warmup rate
  let observed ← field (·.observed) u64
  field (fun _ => ()) (skip 1)  -- `StakeFlags`
  return { vote, amount, activation, deactivation, observed }

def decode (b : ByteArray) : Option StakeDelegation := codec.decode b

/-- Where the fields that a payout writes are.  `Svm.Proof.Lib.Accounts` proves
that they are the codec's `amount`, `deactivation` and `observed`, and that a
payout writes nothing else. -/
private def amountOffset := 4 + metaSize + 32
private def deactivationOffset := amountOffset + 8 + 8
private def observedOffset := deactivationOffset + 8 + 8

def writeReward (b : ByteArray) (amount observed : Nat) (deactivate : Option Nat) : ByteArray :=
  let b := storeLE (storeLE b amountOffset amount 8) observedOffset observed 8
  match deactivate with
  | some epoch => storeLE b deactivationOffset epoch 8
  | none => b
end StakeDelegation
end Svm
