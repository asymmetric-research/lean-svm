import Svm.Spec.Txn.Cost
import Svm.Spec.Txn.Encoding
import Svm.Spec.Hash.LtHash
import Svm.Spec.Leaders
import Svm.Spec.EpochStake

namespace Svm

/-- `FeeRateGovernor`. -/
structure FeeRateGovernor where
  targetLamportsPerSignature : Nat
  targetSignaturesPerSlot : Nat
  minLamportsPerSignature : Nat
  maxLamportsPerSignature : Nat
  burnPercent : Nat

inductive BlockError where
  | rejected
  | costLimit
  | prepare
  | invalidRewardCertificate
  | finalize
  deriving Repr, DecidableEq

/-- A block cannot produce a bank on either a modelling gap or a block error. -/
abbrev BlockResult := Except (Halt BlockError)

/-- A bank: the state of the chain in one slot. -/
structure SlotBank where
  features : FeatureSet
  slot : Nat
  parentSlot : Nat
  /-- The accounts that exist (hold lamports). -/
  account : Pubkey → Option Account
  /-- The accounts as the parent slot left them. -/
  parentAccount : Pubkey → Option Account
  /-- Rent parameters (bincode `Rent`). -/
  rent : ByteArray
  /-- Bincode `EpochSchedule`. -/
  epochSchedule : ByteArray
  /-- Genesis slot parameters, before feature-driven reductions. -/
  slotParamsDefault : SlotParams := {}
  /-- Recent blockhashes with their lamports per signature, oldest first. -/
  blockhashQueue : Array (ByteArray × Nat)
  feeRateGovernor : FeeRateGovernor
  /-- Lamports per signature of the newest blockhash. -/
  lamportsPerSignature : Nat
  /-- Total lamports in existence. -/
  capitalization : Nat
  /-- SIMD-0215 accumulator of all live accounts, updated by `put`. This
  is the full lattice value, not the SIMD-0220 digest used in snapshot hashes. -/
  lthash : ByteArray
  parentBankHash : ByteArray
  parentSignatureCount : Nat
  /-- The cluster's hard forks so far: slot and number of restarts at it
  (Firedancer `fd_hard_fork_t`, Agave `HardForks`). -/
  hardForks : List (Nat × Nat) := []
  /-- The staked vote accounts the leader schedule of the current epoch is
  drawn from (the stakes of two epochs ago). -/
  leaderStakes : Array VoteStake := #[]
  /-- The syscall's current epoch stake snapshot, distinct from the T−2 leader stakes. -/
  epochStakes : EpochStakes
  epochInputs : Epoch.Inputs := {}
  /-- Cost of the transactions of this slot. -/
  cost : CostTracker := {}
  /-- The status cache: the transactions processed on this fork, by the
  blockhash they name, for the blockhashes still in the queue. -/
  processed : List (ByteArray × List ByteArray) := []
  /-- Collected in this slot. -/
  signatureCount : Nat := 0
  executionFees : Nat := 0
  priorityFees : Nat := 0
  /-- Optional journal of addresses written in this slot (including deletions).
  Sparse chained replay uses it to retain writes outside the input capture. -/
  writtenKeys : Option (List Pubkey) := none

namespace SlotBank

def le (n v : Nat) : ByteArray := storeLE (ByteArray.mk (Array.replicate n 0)) 0 v n

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-- The state of an address; an account that does not exist reads as
empty. -/
def get (b : SlotBank) (key : Pubkey) : Account := (b.account key).getD emptyAccount

/-- Store an account state, keeping the lattice hash current.  An account
without lamports ceases to exist. -/
def put (b : SlotBank) (key : Pubkey) (a : Account) : SlotBank :=
  let old := b.account key
  let new := if a.lamports = 0 then none else some a
  let inputs := b.epochInputs
  let inputs := if a.owner == Pubkey.stakeProgram && (old.map (·.owner)) != some Pubkey.stakeProgram then
      {inputs with stakeKeys := inputs.stakeKeys.map fun ks => if ks.contains key then ks else ks.push key}
    else inputs
  { b with
    epochInputs := inputs
    writtenKeys := b.writtenKeys.map (key :: ·)
    account := fun k => if k = key then new else b.account k
    lthash := LtHash.update b.lthash key (old.getD emptyAccount) (new.getD emptyAccount) }

/-- Firedancer `fd_accdb_svm_close_rw`: a write by the runtime itself, which
may create or destroy lamports. -/
def putTracked (b : SlotBank) (key : Pubkey) (a : Account) : SlotBank :=
  let before := (b.get key).lamports
  let b := b.put key a
  { b with capitalization := (b.capitalization + a.lamports + 2 ^ 64 - before) % 2 ^ 64 }

def rentExempt (b : SlotBank) (dataLen : Nat) : Nat := rentExemptMinimum b.rent dataLen

/-- Firedancer `fd_sysvar_account_update`: replace a sysvar's data.  A
sysvar account holds at least its rent exempt balance, and never less than
one lamport. -/
def setSysvar (b : SlotBank) (key : Pubkey) (data : ByteArray) : SlotBank :=
  let old := b.get key
  b.putTracked key
    { lamports := max old.lamports (max (b.rentExempt data.size) 1), data
      owner := Pubkey.sysvarOwner, executable := false }

/-- Firedancer `fd_sysvar_adjust_balance_for_rent`. -/
def toppedUp (b : SlotBank) (a : Account) : Account :=
  { a with lamports := max a.lamports (b.rentExempt a.data.size) }

def epoch (b : SlotBank) : Nat := EpochSchedule.epochOf b.epochSchedule b.slot
def parentEpoch (b : SlotBank) : Nat := EpochSchedule.epochOf b.epochSchedule b.parentSlot

/-- Effective parameters for this slot, including delayed reductions. -/
def slotParams (b : SlotBank) : SlotParams :=
  SlotParams.atSlot b.slotParamsDefault b.features b.epochSchedule b.slot

end SlotBank
end Svm
