import Svm.Spec.Txn.Cost
import Svm.Spec.Txn.Encoding
import Svm.Spec.Hash.LtHash
import Svm.Spec.Leaders
import Svm.Spec.EpochStake
import Svm.Spec.Runtime.AccountStore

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
  /-- Frozen for the slot, including address lookup table reads. -/
  parentStore : AccountStore := {}
  /-- Changes relative to the parent, including explicit deletions. -/
  changes : AccountDelta := ∅
  /-- Rent parameters (bincode `Rent`). -/
  rent : ByteArray
  epochSchedule : EpochSchedule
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

namespace SlotBank

def parentAccount (b : SlotBank) := b.parentStore.lookup
def account (b : SlotBank) := b.changes.lookup b.parentStore
def accounts (b : SlotBank) := b.changes.applyTo b.parentStore

@[simp] theorem lookup_accounts (b : SlotBank) (k : Pubkey) : b.accounts.lookup k = b.account k :=
  AccountDelta.lookup_applyTo ..

def le (n v : Nat) : ByteArray := storeLE (ByteArray.mk (Array.replicate n 0)) 0 v n

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-- The state of an address; an account that does not exist reads as
empty. -/
def get (b : SlotBank) (key : Pubkey) : Account := (b.account key).getD emptyAccount

/-- Publish a write and its updated hash together. The epoch traversal hint
retains the insertion order for newly stake-owned keys. -/
def applyWrite (b : SlotBank) (key : Pubkey) (a : Account) (old : Option Account) (hash : ByteArray) : SlotBank :=
  let inputs := b.epochInputs
  let inputs := if a.owner == Pubkey.stakeProgram && (old.map (·.owner)) != some Pubkey.stakeProgram then
      {inputs with stakeOrder := inputs.stakeOrder.map fun ks => if ks.contains key then ks else ks.push key}
    else inputs
  { b with
    epochInputs := inputs
    changes := b.changes.insert key a.live?, lthash := hash }

/-- A zero-lamport write deletes the address. -/
def put (b : SlotBank) (key : Pubkey) (a : Account) : SlotBank :=
  let old := b.account key
  b.applyWrite key a old (LtHash.update b.lthash key (old.getD emptyAccount) (a.stored?.getD emptyAccount))

theorem account_put (b : SlotBank) (k q : Pubkey) (a : Account) :
    (b.put k a).account q = if q = k then a.stored? else b.account q := by
  by_cases h : q = k
  · subst q; simp only [put, applyWrite, account, AccountDelta.lookup, Std.ExtTreeMap.getElem?_insert_self,
      Account.map_live?, ite_true]
  · simp only [put, applyWrite, account, AccountDelta.lookup, Std.ExtTreeMap.getElem?_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq, ite_eq_right (Ne.symm h), ite_eq_right h]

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
