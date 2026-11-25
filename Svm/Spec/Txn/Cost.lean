import Svm.Spec.Txn.Execute
import Svm.Spec.SlotParams

/-!
# Transaction cost

Models: Firedancer `fd_cost_tracker_calculate_cost`,
`fd_cost_tracker_try_add_cost` (`src/flamenco/runtime/fd_cost_tracker.c`).
Agave: `cost-model/src/cost_model.rs`, `cost_tracker.rs`.

Every transaction in a block is charged a cost in compute-unit-like units:
for its signatures, its write locks, its instruction data, the compute
units it used and the account data it loaded.  A block may not exceed a
total cost, nor a cost per writable account, nor an amount of newly
allocated account data; a transaction that does not fit makes the block
invalid.
-/

namespace Svm

/-- Cost of one transaction signature, and of one signature checked by each
precompile. -/
def costPerSignature : Nat := 720
def costPerEd25519Signature : Nat := 2400
def costPerSecp256k1Signature : Nat := 6690
def costPerSecp256r1Signature : Nat := 4800
/-- Cost of one write lock. -/
def costPerWriteLock : Nat := 300
/-- Instruction data bytes per cost unit. -/
def instrDataBytesPerUnit : Nat := 4
/-- Loaded account data is charged per page of this size. -/
def accountDataCostPageSize : Nat := 32 * 1024
/-- Cost of one such page. -/
def accountDataPageCost : Nat := 8

structure TxnCost where
  /-- Sum of the cost components. -/
  units : Nat
  /-- Account data the transaction asks the system program to allocate. -/
  allocatedDataSize : Nat

def sat32 (n : Nat) : Nat := min n (2 ^ 32 - 1)

namespace Txn

/-- Number of accounts the message marks writable. -/
def numWritableInMessage (tx : Txn) : Nat :=
  let total := tx.staticKeys.size +
    (if tx.version = .v0 then tx.lookups.foldl (fun n l => n + l.writable.size + l.readonly.size) 0 else 0)
  ((List.range total).filter tx.isWritableInMessage).length

/-- Firedancer `get_signature_cost`. -/
def signatureCost (tx : Txn) : Nat :=
  let count (prog : Pubkey) : Nat :=
    tx.instrs.foldl (init := 0) fun n ix =>
      if ix.data.size > 0 && tx.staticKeys[ix.programIdx]? == some prog then n + (ix.data.get! 0).toNat
      else n
  sat32 (sat32 (sat32 (sat32 (costPerSignature * tx.numSignatures)
      + sat32 (costPerSecp256k1Signature * sat32 (count Pubkey.secp256k1Precompile)))
    + sat32 (costPerEd25519Signature * sat32 (count Pubkey.ed25519Precompile)))
    + sat32 (costPerSecp256r1Signature * sat32 (count Pubkey.secp256r1Precompile)))

/-- Firedancer `calculate_allocated_accounts_data_size`: the space the
transaction's system program instructions request.  Any undecodable or
oversized request makes the estimate zero. -/
def allocatedDataSize (tx : Txn) (allowPrefund : Bool) : Nat :=
  let spaces : Option Nat := tx.instrs.foldl (init := some 0) fun acc ix => do
    let total ← acc
    if tx.staticKeys[ix.programIdx]? ≠ some Pubkey.systemProgram then return total
    let space ← match System.decode ix.data with
      | none => none
      | some (.createAccount _ space _) => some space
      | some (.createAccountWithSeed _ _ _ space _) => some space
      | some (.allocate space) => some space
      | some (.allocateWithSeed _ _ space _) => some space
      | some (.createAccountAllowPrefund _ space _) => if allowPrefund then some space else none
      | some _ => some 0
    if space > maxPermittedDataLength then none
    return min (total + space) (2 ^ 64 - 1)
  min (2 * maxPermittedDataLength) (spaces.getD 0)

end Txn

/-- SIMD-0458: `fd_cost_tracker_calculate_cost` uses the ordinary cost
components for simple votes too. There is no separate vote CU ceiling. -/
def txnCost (features : FeatureSet) (tx : Txn) (o : TxnOutcome) : TxnCost :=
  let dataBytes := sat32 (tx.instrs.foldl (· + ·.data.size) 0) / instrDataBytesPerUnit
  -- A transaction without effect is charged everything it asked for.
  let execution := match o.stage with
    | .executed => sat32 o.budget.unitLimit - sat32 o.computeUnitsLeft
    | .noop => sat32 o.budget.unitLimit
    | _ => 0
  let loaded := if o.stage = .noop then o.budget.loadedAccountsDataSizeLimit else o.loadedAccountsDataSize
  let loadedCost :=
    sat32 ((sat32 (sat32 loaded + accountDataCostPageSize) - 1) / accountDataCostPageSize * accountDataPageCost)
  { units := sat32 (sat32 (sat32 (sat32 (tx.signatureCost + sat32 (costPerWriteLock * tx.numWritableInMessage))
        + dataBytes) + execution) + loadedCost)
    allocatedDataSize := tx.allocatedDataSize (features.active .create_account_allow_prefund) }

/-- The costs accumulated in a block so far. -/
structure CostTracker where
  blockCost : Nat := 0
  allocatedDataSize : Nat := 0
  /-- Cost charged to each account written so far. -/
  accountCost : List (Pubkey × Nat) := []

namespace CostTracker

/-- SIMD-0286 (`fd_cost_tracker_init`): the 100M feature scales the effective slot's
compute limits, but does not scale its account-data allocation limit. -/
def blockCostLimit (features : FeatureSet) (params : SlotParams) : Nat :=
  if features.active .raise_block_limits_to_100m then min (params.maxBlockUnits * 100) (2 ^ 64 - 1) / 60
  else params.maxBlockUnits

def accountCostLimit (features : FeatureSet) (params : SlotParams) : Nat :=
  -- SIMD-0306 follows the block limit even when SIMD-0525 shortens the slot.
  if features.active .raise_block_limits_to_100m then min (params.maxWritableAccountUnits * 100) (2 ^ 64 - 1) / 60
  else params.maxWritableAccountUnits

/-- Firedancer `fd_cost_tracker_try_add_cost`: `none` if the transaction
does not fit in the block.  `writable` are the accounts it may write. -/
def tryAdd (t : CostTracker) (features : FeatureSet) (params : SlotParams) (writable : List Pubkey) (c : TxnCost) :
    Option CostTracker :=
  let limit := accountCostLimit features params
  let costOf (k : Pubkey) : Option Nat := (t.accountCost.find? (·.1 = k)).map (·.2)
  if t.blockCost + c.units > blockCostLimit features params then none
  else if c.units > limit then none
  else if t.allocatedDataSize + c.allocatedDataSize > params.maxBlockAccountsDataSizeDelta then none
  else if writable.any fun k => (costOf k).any fun x => x + c.units > limit then none
  else
    some { blockCost := t.blockCost + c.units
           allocatedDataSize := t.allocatedDataSize + c.allocatedDataSize
           accountCost := writable.foldl (init := t.accountCost) fun acc k =>
             if acc.any (·.1 = k) then acc.map fun (k', x) => if k' = k then (k', sat32 (x + c.units)) else (k', x)
             else (k, c.units) :: acc }

end CostTracker
end Svm
