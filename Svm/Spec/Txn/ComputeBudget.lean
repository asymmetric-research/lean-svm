import Svm.Spec.Txn.Message
import Svm.Spec.Txn.Error
import Svm.Spec.Codec

/-!
# Compute budget and fees

What a transaction may consume, and what it pays.

Models: Firedancer `fd_executor_compute_budget_program_execute_instructions`,
`fd_sanitize_compute_unit_limits` (`program/fd_compute_budget_program.c`),
`fd_executor_sanitize_txn_v1_config`, `fd_executor_calculate_fee`
(`fd_executor.c`).
Agave: `compute-budget-instruction`, `solana-fee`.

Legacy and v0 transactions set their limits with compute budget
instructions; SIMD-0385 v1 transactions carry them in the message header
and specify a priority fee in lamports, not a price per CU.
-/

namespace Svm

/-- `FD_MAX_COMPUTE_UNIT_LIMIT`. -/
def maxComputeUnitLimit : Nat := 1400000
/-- `FD_VM_LOADED_ACCOUNTS_DATA_SIZE_LIMIT` (64 MiB). -/
def maxLoadedAccountsDataSize : Nat := 64 * 1024 * 1024
/-- `FD_RUNTIME_FEE_STRUCTURE_LAMPORTS_PER_SIGNATURE`. -/
def lamportsPerSignature : Nat := 5000

structure ComputeBudget where
  unitLimit : Nat := 200000
  /-- Micro-lamports per compute unit. -/
  unitPrice : Nat := 0
  heapSize : Nat := 32 * 1024
  loadedAccountsDataSizeLimit : Nat := maxLoadedAccountsDataSize
  /-- v1: the priority fee in lamports, given directly. -/
  priorityFeeLamports : Option Nat := none

/-- A decoded compute budget instruction (borsh, one-byte tag; trailing
bytes ignored).  Tag 0, the retired `RequestUnits`, decodes but is
rejected. -/
inductive ComputeBudgetInstr where
  | requestUnitsDeprecated
  | requestHeapFrame (bytes : Nat)
  | setComputeUnitLimit (units : Nat)
  | setComputeUnitPrice (microLamports : Nat)
  | setLoadedAccountsDataSizeLimit (bytes : Nat)

open Bincode Codec in
/-- borsh `ComputeBudgetInstruction`: a one-byte tag, then the fields. -/
def ComputeBudgetInstr.codec : Codec ComputeBudgetInstr := variants u8 [
  ⟨0, skip 8, fun () => .requestUnitsDeprecated, fun | .requestUnitsDeprecated => some () | _ => none⟩,
  ⟨1, u32, .requestHeapFrame, fun | .requestHeapFrame n => some n | _ => none⟩,
  ⟨2, u32, .setComputeUnitLimit, fun | .setComputeUnitLimit n => some n | _ => none⟩,
  ⟨3, u64, .setComputeUnitPrice, fun | .setComputeUnitPrice n => some n | _ => none⟩,
  ⟨4, u32, .setLoadedAccountsDataSizeLimit, fun | .setLoadedAccountsDataSizeLimit n => some n | _ => none⟩]

def ComputeBudgetInstr.decode (d : ByteArray) : Option ComputeBudgetInstr := ComputeBudgetInstr.codec.decode d

/-- SIMD-0170: programs whose instructions get the small default compute allowance
(Firedancer `get_program_kind` = builtin): the builtins that will not move
to BPF. The SIMD's list includes Vote; since SIMD-0387, `get_program_kind`
budgets Vote like a migrated program even though it still executes natively. -/
def cheapBuiltins : List Pubkey :=
  [ Pubkey.systemProgram, Pubkey.computeBudgetProgram, Pubkey.bpfLoaderUpgradeable,
    Pubkey.bpfLoaderDeprecated, Pubkey.bpfLoader, Pubkey.loaderV4, Pubkey.secp256k1Precompile,
    Pubkey.ed25519Precompile ]

/-- What the compute budget instructions of a transaction ask for. -/
structure BudgetRequest where
  heap : Option (Nat × Nat) := none      -- instruction index, bytes
  unitLimit : Option Nat := none
  unitPrice : Option Nat := none
  loadedLimit : Option Nat := none

/-- Firedancer `fd_executor_compute_budget_program_execute_instructions`:
every kind of request at most once, each well-formed. -/
def Txn.budgetRequest (tx : Txn) : Except TxnError BudgetRequest := do
  let mut r : BudgetRequest := {}
  for i in [0:tx.instrs.size] do
    let ix := tx.instrs[i]!
    if tx.staticKeys[ix.programIdx]? ≠ some Pubkey.computeBudgetProgram then continue
    match ComputeBudgetInstr.decode ix.data with
    | some (.requestHeapFrame n) =>
      if r.heap.isSome then throw .duplicateInstruction
      r := { r with heap := some (i, n) }
    | some (.setComputeUnitLimit n) =>
      if r.unitLimit.isSome then throw .duplicateInstruction
      r := { r with unitLimit := some n }
    | some (.setComputeUnitPrice n) =>
      if r.unitPrice.isSome then throw .duplicateInstruction
      r := { r with unitPrice := some n }
    | some (.setLoadedAccountsDataSizeLimit n) =>
      if r.loadedLimit.isSome then throw .duplicateInstruction
      r := { r with loadedLimit := some n }
    | some .requestUnitsDeprecated | none =>
      throw (.instructionError i .invalidInstructionData)
  return r

/-- Firedancer `fd_sanitize_compute_unit_limits`.  Without an explicit
limit a transaction gets 3000 units per cheap builtin instruction and
200000 per other instruction. -/
def BudgetRequest.sanitize (r : BudgetRequest) (tx : Txn) : Except TxnError ComputeBudget := do
  if let some (i, n) := r.heap then
    if n < 32 * 1024 || n > 256 * 1024 || n % 1024 ≠ 0 then
      throw (.instructionError i .invalidInstructionData)
  let cheap := (tx.instrs.filter fun ix =>
    (tx.staticKeys[ix.programIdx]?.map cheapBuiltins.contains).getD false).size
  let limit := r.unitLimit.getD (3000 * cheap + 200000 * (tx.instrs.size - cheap))
  if r.loadedLimit = some 0 then throw .invalidLoadedAccountsDataSizeLimit
  return { unitLimit := min maxComputeUnitLimit limit
           unitPrice := r.unitPrice.getD 0
           heapSize := (r.heap.map (·.2)).getD (32 * 1024)
           loadedAccountsDataSizeLimit :=
             min maxLoadedAccountsDataSize (r.loadedLimit.getD maxLoadedAccountsDataSize) }

/-- The budget source is known before account checks; its limits are applied afterwards. -/
inductive PendingBudget where
  | instructions (request : BudgetRequest)
  | header (config : V1Config)

/-- Malformed or duplicate budget instructions reject immediately. A v1
transaction takes its budget from the header instead of scanning instructions. -/
def Txn.readBudget (tx : Txn) : Except TxnError PendingBudget := do
  if tx.version = .v1 then return .header tx.v1
  return .instructions (← tx.budgetRequest)

/-- Only after account checks can an invalid heap or loaded-data limit reject. -/
def PendingBudget.resolve (pending : PendingBudget) (tx : Txn) : Except TxnError ComputeBudget :=
  match pending with
  | .instructions r => r.sanitize tx
  | .header cfg => .ok {
      unitLimit := min maxComputeUnitLimit (cfg.computeUnitLimit.getD 0)
      heapSize := cfg.heapSize.getD (32 * 1024)
      loadedAccountsDataSizeLimit := min maxLoadedAccountsDataSize (cfg.loadedAccountsDataSizeLimit.getD 0)
      priorityFeeLamports := some (cfg.priorityFee.getD 0) }

/-- Firedancer `fd_get_prioritization_fee`: price times limit, in
micro-lamports, rounded up to lamports. -/
def ComputeBudget.priorityFee (b : ComputeBudget) : Nat :=
  match b.priorityFeeLamports with
  | some l => l
  | none => min ((b.unitPrice * b.unitLimit + 999999) / 1000000) (2 ^ 64 - 1)

/-- Firedancer `fd_executor_calculate_fee`: the signature fee.  Each
precompile instruction adds the signature count in its first data byte. -/
def Txn.signatureFee (tx : Txn) : Nat :=
  let extra := tx.instrs.foldl (init := 0) fun n ix =>
    if (tx.staticKeys[ix.programIdx]?.map precompiles.contains).getD false && ix.data.size > 0
    then n + (ix.data.get! 0).toNat else n
  lamportsPerSignature * (tx.numSignatures + extra)

end Svm
