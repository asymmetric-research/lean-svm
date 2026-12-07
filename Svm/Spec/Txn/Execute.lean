import Svm.Spec.Txn.ComputeBudget
import Svm.Spec.Txn.RentState
import Svm.Spec.Txn.Alut
import Svm.Spec.Runtime.Executor

/-!
# Transaction execution

Models: Firedancer `fd_runtime_prepare_and_execute_txn`,
`fd_runtime_pre_execute_check` (`src/flamenco/runtime/fd_runtime.c`) and
the checks it calls in `fd_executor.c` (`fd_executor_setup_accounts_for_txn`,
`fd_check_transaction_age`, `fd_executor_validate_transaction_fee_payer`,
`fd_executor_load_transaction_accounts`, `fd_execute_txn`,
`fd_executor_txn_check`).
Agave: `svm/src/transaction_processor.rs`, `account_loader.rs`,
`runtime/src/bank/check_transactions.rs`.

A transaction goes through these stages; where it stops decides what it
costs and what it changes:

1. *Sanity*: version, budget request, account list (lookup tables, at most
   64 distinct accounts), budget limits, age (recent blockhash or durable nonce).  A
   failure here means the transaction cannot be in a block at all.
2. *Fee payer*: it must be a system account able to pay the fee.
3. *Loading*: the accounts' total size must be within the limit and every
   instruction's program must exist.  A failure makes the transaction
   *fees-only*: it is in the block, pays its fee, and does nothing else.
4. *Execution*: the instructions run in order; the first failure stops
   them.  Then no writable account may have become rent paying, and the
   lamports of the writable accounts must add up as before.  A failed
   transaction keeps only the fee payment and the advanced nonce.

A transaction the bank has already processed is rejected
(`Bank.alreadyProcessed`, the status cache), unless it uses a durable nonce:
the nonce, which each use advances, protects those.

`executeTxn` starts after wire authentication. `executeWireBlock` verifies
the signed packets before passing their parsed transactions to execution.
Commit (including account hashing and status-cache insertion) is a block
operation; bundles are not modelled.
-/

namespace Svm

/-- `FD_TRANSACTION_ACCOUNT_BASE_SIZE`: what each loaded account counts
besides its data. -/
def transactionAccountBaseSize : Nat := 64
/-- `FD_ADDRESS_LOOKUP_TABLE_BASE_SIZE`: what each lookup table counts. -/
def addressLookupTableBaseSize : Nat := 8248
/-- `FD_SYSVAR_RECENT_HASHES_CAP`: maximum age of a recent blockhash. -/
def maxBlockhashAge : Nat := 150
/-- `get_transaction_account_lock_limit`. -/
def maxTxnAccounts : Nat := 64

/-- What a transaction executes against. -/
structure Bank where
  features : FeatureSet
  slot : Nat
  sysvars : SysvarCache
  epochStakes : EpochStakes
  /-- Recent blockhashes with their lamports per signature, oldest first. -/
  blockhashQueue : Array (ByteArray × Nat)
  /-- The accounts that exist (hold lamports). -/
  account : Pubkey → Option Account
  /-- The accounts as the parent slot left them.  Address lookup tables are
  read from there: a change to one takes effect in the next slot.  (Program
  data is read from the current state and refused if it was deployed in
  this slot, `bpfLoaderExecute`: reading it from the parent would run the
  old code of a program upgraded earlier in the block.) -/
  parentAccount : Pubkey → Option Account := account
  /-- The status cache: whether this message, with this blockhash, was
  processed before on the bank's fork (Firedancer `fd_txncache_query`).  A
  slot bank keys this lookup by the recent blockhash and the domain-separated
  BLAKE3 hash of the serialized message, excluding signatures. -/
  alreadyProcessed : Txn → Bool := fun _ => false

/-- How far a transaction got. -/
inductive TxnStage where
  /-- Not valid for inclusion in a block. -/
  | rejected
  /-- Included without any effect, not even a fee
  (`relax_fee_payer_constraint`). -/
  | noop
  /-- Included; only the fee is paid and the nonce advanced. -/
  | feesOnly
  /-- Its instructions were executed (successfully or not). -/
  | executed
  deriving DecidableEq, Repr

/-- A durable nonce transaction: index of the nonce account and its data
with the nonce advanced. -/
structure NonceInfo where
  index : Nat
  advancedData : ByteArray

/-- An account that does not exist. -/
def emptyAccount : Account :=
  { lamports := 0, data := ByteArray.empty, owner := Pubkey.systemProgram, executable := false }

namespace Txn

/-- Firedancer `fd_sysvar_instructions_serialize_account`: the instructions
sysvar account of a transaction. -/
def instructionsSysvar (tx : Txn) (keys : Array Pubkey) (writable : Array Bool) : Account :=
  let u16 := Bytes.le 2
  let body (ix : CompiledInstr) : ByteArray :=
    ix.accounts.foldl (init := u16 ix.accounts.size) (fun b idx =>
      let flags : UInt8 := (if tx.isSigner idx then 1 else 0) + (if writable.getD idx false then 2 else 0)
      b ++ ByteArray.mk #[flags] ++ (keys[idx]?.getD .zero).bytes)
    ++ (keys[ix.programIdx]?.getD .zero).bytes
    ++ u16 ix.data.size ++ ix.data
  let bodies := tx.instrs.map body
  -- Offsets of the instructions, after the count and the offset table.
  let (offsets, _) := bodies.foldl (init := (ByteArray.empty, 2 + 2 * tx.instrs.size))
    fun (acc, off) b => (acc ++ u16 off, off + b.size)
  { lamports := 0, owner := Pubkey.sysvarOwner, executable := false
    data := u16 tx.instrs.size ++ offsets ++ bodies.foldl (· ++ ·) ByteArray.empty ++ u16 0 }

/-- Firedancer `fd_sysvar_instructions_offsets_overflow`: an instruction
would start past what a 16-bit offset can express (v1 only). -/
def instructionsSysvarOverflows (tx : Txn) : Bool :=
  (tx.instrs.foldl (init := (false, 2 + 2 * tx.instrs.size)) fun (bad, off) ix =>
    (bad || off > 65535, off + 2 + 33 * ix.accounts.size + 32 + 2 + ix.data.size)).1

end Txn

/-- Only a funded, system-owned, initialized nonce of the current version can
stand in for a recent blockhash. The System decoder also accepts legacy states. -/
def storedNonce (acct : Account) : Option (Pubkey × ByteArray) :=
  if acct.lamports = 0 || acct.owner ≠ Pubkey.systemProgram then none
  else match System.NonceState.decode acct.data with
    | some ⟨1, some (authority, durable, _)⟩ => some (authority, durable)
    | _ => none

/-- The durable nonce a transaction uses, if its recent blockhash is one:
its first instruction advances a nonce account that holds that value and
whose authority signed.  The result names the account and its data with the
nonce advanced. -/
def nonceUse (bank : Bank) (tx : Txn) (keys : Array Pubkey) (writable : Array Bool)
    (accounts : Array Account) : Option NonceInfo := do
  let last := bank.blockhashQueue.back?.getD (ByteArray.empty, 0)
  let next := System.durableNonce last.1
  guard (next ≠ tx.recentBlockhash)
  let ix ← tx.instrs[0]?
  let nonceIdx ← ix.accounts[0]?
  guard (tx.staticKeys[ix.programIdx]? = some Pubkey.systemProgram)
  guard (4 ≤ ix.data.size)
  guard (loadLE ix.data 0 4 = 4)
  -- SIMD-0242: a lookup-table key cannot make a stale blockhash usable as a nonce.
  guard (writable.getD nonceIdx false && nonceIdx < tx.staticKeys.size)
  let acct ← accounts[nonceIdx]?
  let (authority, durable) ← storedNonce acct
  guard (durable = tx.recentBlockhash)
  guard (ix.accounts.any fun i => tx.isSigner i && keys[i]? = some authority)
  let advanced : System.NonceState := ⟨1, some (authority, next, last.2)⟩
  let enc := advanced.encode
  guard (enc.size ≤ acct.data.size)
  return { index := nonceIdx, advancedData := enc.copySlice 0 acct.data 0 enc.size }

/-- Firedancer `fd_check_transaction_age`: the recent blockhash is recent
enough, or the transaction advances a durable nonce that equals it.  Every
failure of the nonce is a "blockhash not found" to the outside. -/
def checkAge (bank : Bank) (tx : Txn) (keys : Array Pubkey) (writable : Array Bool)
    (accounts : Array Account) : Except TxnError (Option NonceInfo) :=
  let age? := (bank.blockhashQueue.reverse.findIdx? (·.1 = tx.recentBlockhash))
  if (age?.map (decide <| · ≤ maxBlockhashAge)).getD false then .ok none
  else match nonceUse bank tx keys writable accounts with
    | some n => .ok (some n)
    | none => .error .blockhashNotFound

/-- Firedancer `fd_validate_fee_payer`: the balance left after the fee. -/
def validateFeePayer (bank : Bank) (rent : RentSysvar) (acct : Account) (fee : Nat) :
    Except TxnError Nat :=
  if acct.lamports = 0 then .error .invalidAccountForFee
  else if acct.owner ≠ Pubkey.systemProgram then .error .invalidAccountForFee
  else
    -- A nonce account must stay rent exempt.
    let minBalance : Except TxnError Nat :=
      if acct.data.size = 0 then .ok 0
      else if acct.data.size ≠ 80 then .error .invalidAccountForFee
      else match (System.NonceState.decode acct.data).bind (·.data) with
        | some _ => .ok (rentExemptMinimum rent 80)
        | none => .error .invalidAccountForFee
    match minBalance with
    | .error e => .error e
    | .ok minBalance =>
      if minBalance > acct.lamports || fee > acct.lamports - minBalance then
        .error .insufficientFundsForFee
      else if !staticRentTransitionAllowed rent acct.lamports (acct.lamports - fee) acct.data.size
          (bank.features.active .relax_post_exec_min_balance_check) then
        .error .insufficientFundsForRent
      else .ok (acct.lamports - fee)

/-- The program-data account of an upgradeable program. -/
def programDataOf (a : Account) : Option Pubkey :=
  if a.owner ≠ Pubkey.bpfLoaderUpgradeable then none
  else match LoaderState.decode a.data with
    | some (.program pd) => some pd
    | _ => none

private inductive LoadCharge where
  | bytes (size : Nat)
  | instructionsOverflow

private def loadCharges (bank : Bank) (tx : Txn) (keys : Array Pubkey) (accounts : Array Account) :
    Array LoadCharge := Id.run do
  let floor := bank.features.active .loaderv3_programdata_size_floor
  let mut counted : Array Pubkey := #[]
  let mut charges := #[LoadCharge.bytes (addressLookupTableBaseSize * tx.lookups.size)]
  for h : i in [0:keys.size] do
    let key := keys[i]
    -- `fd_sysvar_instructions_serialize_account`: an instructions sysvar
    -- whose offsets overflow fails at its own place in the meter, after the
    -- accounts before it have been counted.
    if i ≠ 0 && key = Pubkey.sysvarInstructions && tx.instructionsSysvarOverflows then
      return charges.push .instructionsOverflow
    let a := accounts.getD i default
    if i = 0 || (key ≠ Pubkey.sysvarInstructions && a.lamports ≠ 0) then
      charges := charges.push (.bytes (transactionAccountBaseSize + a.data.size))
    -- The program data of an upgradeable program counts too, once, unless
    -- the transaction names it itself.
    let some pd := programDataOf a | continue
    if keys.contains pd || counted.contains pd then continue
    let live := bank.account pd
    -- The floor charges the base plus at least the metadata size, even for
    -- absent ProgramData. Without the floor an absent account costs nothing.
    let extra := if floor then
        transactionAccountBaseSize + max ((live.map (·.data.size)).getD 0) programdataMetadataSize
      else (live.map fun p => transactionAccountBaseSize + p.data.size).getD 0
    charges := charges.push (.bytes extra)
    counted := counted.push pd
  return charges

/-- On error, report the size before an unrepresentable charge, or the size
including the first representable charge that exceeded the limit. -/
private def meterLoadCharges (limit : Nat) (charges : Array LoadCharge) : Except Nat Nat :=
  charges.foldlM (init := 0) fun size charge => do
    let .bytes delta := charge | throw size
    if delta > 2 ^ 32 - 1 then throw size
    let total := size + delta
    if total > limit then throw total
    return total

private def checkLoadedPrograms (tx : Txn) (accounts : Array Account) : Except TxnError Unit := do
  for ix in tx.instrs do
    let some p := accounts[ix.programIdx]? | throw .programAccountNotFound
    if p.lamports = 0 then throw .programAccountNotFound
    -- SIMD-0162 / SIMD-0186: validate the loader, not the executable bit.
    if p.owner ≠ Pubkey.nativeLoader && !bpfLoaders.contains p.owner && p.owner ≠ Pubkey.loaderV4 then
      throw .invalidProgramForExecution

/-- SIMD-0186 (`fd_executor_load_transaction_accounts`): meter the ordered
account charges before checking the programs. Failures retain the metered size. -/
def loadAccounts (bank : Bank) (tx : Txn) (keys : Array Pubkey) (accounts : Array Account)
    (limit : Nat) : Nat × Except TxnError Unit :=
  match meterLoadCharges limit (loadCharges bank tx keys accounts) with
  | .error size => (size, .error .maxLoadedAccountsDataSizeExceeded)
  | .ok size => (size, checkLoadedPrograms tx accounts)

/-- Firedancer `fd_executor_txn_check`: after successful execution, no
writable account may have become rent paying (the incinerator excepted),
and the writable accounts' lamports must add up as before. -/
def checkAfter (bank : Bank) (rent : RentSysvar) (keys : Array Pubkey) (writable : Array Bool)
    (before after : Array Account) (feePayerLamports : Nat) : Except TxnError Unit :=
  let relax := bank.features.active .relax_post_exec_min_balance_check
  -- The writable accounts, and what each held when execution started: the
  -- fee payer has paid the fee by then.
  let idx := (List.range keys.size).filter fun i => writable.getD i false
  let start (i : Nat) : Nat := if i = 0 then feePayerLamports else (before.getD i default).lamports
  let rentOk (i : Nat) : Bool :=
    let b := before.getD i default
    let a := after.getD i default
    let pre := preRentState (start i) b.data.size (rentExemptMinimum rent b.data.size) relax
    let relaxed := relax && b.data.size ≥ a.data.size && pre = .rentExempt && b.owner = a.owner
    let post := postRentState a.lamports a.data.size (rentExemptMinimum rent a.data.size) pre (start i) relaxed
    keys.getD i default = Pubkey.incinerator || rentTransitionAllowed pre post
  if !idx.all rentOk then .error .insufficientFundsForRent
  else if (idx.map start).sum ≠ (idx.map fun i => (after.getD i default).lamports).sum then
    .error .unbalancedTransaction
  else .ok ()

/-- Resolve a compiled instruction's transaction positions and privileges. -/
def Txn.instrInfo (tx : Txn) (writable : Array Bool) (ix : CompiledInstr) : InstrInfo :=
  { programIdx := ix.programIdx, data := ix.data
    accounts := ix.accounts.map fun idx =>
      { indexInTxn := idx, indexInCaller := idx, isWritable := writable.getD idx false
        isSigner := tx.isSigner idx } }

/-- Scratch state and metering at the point the instruction loop stopped.
Only a modelled status can be turned into a transaction outcome. -/
structure InstructionRun where
  txn : TxnCtx
  cuLeft : Nat
  status : Completion (Nat × InstrError)

/-- Firedancer `fd_execute_txn`: run the instructions in order. -/
def runInstructions (env : ExecEnv) (tx : Txn) (writable : Array Bool) (t : TxnCtx) (cu : Nat) :
    (i : Nat) → (fuel : Nat) → InstructionRun
  | _, 0 => ⟨t, cu, .ok ()⟩
  | i, fuel + 1 =>
    match tx.instrs[i]? with
    | none => ⟨t, cu, .ok ()⟩
    | some ix =>
      let o := executeTopLevel env t (tx.instrInfo writable ix) cu i
      match o.result with
      | .gap g => ⟨o.txn, o.cu, .gap g⟩
      | .error e => ⟨o.txn, o.cu, .error (i, e)⟩
      | .ok () => runInstructions env tx writable o.txn o.cu (i + 1) fuel

/-- A transaction that may be included: what the checks up to its age
established. -/
structure Admitted where
  rent : RentSysvar
  keys : Array Pubkey
  writable : Array Bool
  before : Array Account
  budget : ComputeBudget
  /-- The durable nonce the transaction uses, if it uses one. -/
  nonce : Option NonceInfo

/-- Admission and the result of charging the fee payer. The priority fee
comes from the admitted budget. -/
structure PaidTxn where
  admitted : Admitted
  signatureFee : Nat
  feePayerLamports : Nat

/-- Admission, fee payment and the result of running the instruction loop. -/
structure ExecutedTxn extends PaidTxn where
  loadedDataSize : Nat
  after : Array Account
  cuLeft : Nat
  returnData : ReturnData

/-- Where transaction processing stopped, carrying the state reached there.
An executed failure retains its instruction effects for observation. -/
inductive TxnOutcome where
  | rejected (err : TxnError)
  | noop (admitted : Admitted) (err : TxnError)
  | feesOnly (paid : PaidTxn) (loadedDataSize : Nat) (err : TxnError)
  | executed (run : ExecutedTxn) (err : Option TxnError)

namespace TxnOutcome

def stage : TxnOutcome → TxnStage
  | .rejected .. => .rejected
  | .noop .. => .noop
  | .feesOnly .. => .feesOnly
  | .executed .. => .executed

def error : TxnOutcome → Option TxnError
  | .rejected e | .noop _ e | .feesOnly _ _ e => some e
  | .executed _ err => err

def admitted? : TxnOutcome → Option Admitted
  | .rejected .. => none
  | .noop a .. => some a
  | .feesOnly p .. => some p.admitted
  | .executed r .. => some r.admitted

def paid? : TxnOutcome → Option PaidTxn
  | .rejected .. | .noop .. => none
  | .feesOnly p .. => some p
  | .executed r .. => some r.toPaidTxn

/-- Accounts named by an included transaction, in message order. -/
def keys (o : TxnOutcome) : Array Pubkey := (o.admitted?.map Admitted.keys).getD #[]
def writable (o : TxnOutcome) : Array Bool := (o.admitted?.map Admitted.writable).getD #[]
def before (o : TxnOutcome) : Array Account := (o.admitted?.map Admitted.before).getD #[]
def nonce (o : TxnOutcome) : Option NonceInfo := o.admitted?.bind Admitted.nonce

def signatureFee (o : TxnOutcome) : Nat := (o.paid?.map PaidTxn.signatureFee).getD 0
def priorityFee (o : TxnOutcome) : Nat := (o.paid?.map (·.admitted.budget.priorityFee)).getD 0
def feePayerLamports (o : TxnOutcome) : Nat := (o.paid?.map PaidTxn.feePayerLamports).getD 0

/-- Scratch account states exposed by execution, including a failed run. -/
def after : TxnOutcome → Array Account
  | .executed r _ => r.after
  | _ => #[]

def unitLimit (o : TxnOutcome) : Nat := (o.admitted?.map (·.budget.unitLimit)).getD 0

/-- A no-op consumes its whole compute limit (`0` left); a fees-only load
failure consumes none (`unitLimit` left). -/
def computeUnitsLeft : TxnOutcome → Nat
  | .executed r _ => r.cuLeft
  | .feesOnly p .. => p.admitted.budget.unitLimit
  | .noop .. | .rejected .. => 0

def loadedAccountsDataSize : TxnOutcome → Nat
  | .rejected .. => 0
  | .noop a .. => a.budget.loadedAccountsDataSizeLimit
  | .feesOnly _ size _ => size
  | .executed r _ => r.loadedDataSize

end TxnOutcome

/-- Resolve lookup tables against the parent, then check the lock limit and
uniqueness on the complete key list, including the static keys. -/
def Txn.admissionKeys (tx : Txn) (bank : Bank) : Except TxnError (Array Pubkey) := do
  let slotHashes := bank.sysvars.slotHashes.map fun s => s.entries.map Prod.fst
  if tx.version = .v0 && slotHashes.isNone then throw .accountNotFound
  let lookedUp ← tx.lookupKeys bank.slot (slotHashes.getD #[]) bank.parentAccount
  let keys := tx.staticKeys ++ lookedUp
  if keys.size > maxTxnAccounts then .error .tooManyAccountLocks
  else if (List.finRange keys.size).any fun i => (keys.extract (i.1 + 1) keys.size).contains keys[i] then
    .error .accountLoadedTwice
  else return keys

/-- Read the budget request before checking accounts, but resolve its limits
afterwards. Admission ends with the age check. -/
def admitTxn (bank : Bank) (tx : Txn) : Except TxnError Admitted := do
  if tx.version = .v1 && !bank.features.active .enable_tx_v1 then throw .unsupportedVersion
  let pending ← tx.readBudget
  let some rent := bank.sysvars.rent | throw .accountNotFound
  let keys ← tx.admissionKeys bank
  let budget ← pending.resolve tx
  let writable := (Array.range keys.size).map (tx.isWritable keys)
  let before := keys.map fun k => (bank.account k).getD emptyAccount
  let nonce ← checkAge bank tx keys writable before
  return { rent, keys, writable, before, budget, nonce }

/-- Transaction accounts at the start of instruction execution, after paying
the fee and materializing the instructions sysvar. -/
def Admitted.instructionContext (a : Admitted) (tx : Txn) (feePayerLamports : Nat) : TxnCtx :=
  let payer := a.before[0]?.getD emptyAccount
  let accounts := (a.before.set! 0 {payer with lamports := feePayerLamports}).mapIdx fun i acct =>
    if a.keys.getD i default = Pubkey.sysvarInstructions then tx.instructionsSysvar a.keys a.writable else acct
  { keys := a.keys, accounts, txnInstrData := tx.instrs.map (·.data) }

/-- Environment passed to the instructions of an admitted transaction. The
bank supplies any separately loaded program-data accounts. -/
def Admitted.executionEnv (a : Admitted) (bank : Bank) (accounts : Array Account) : ExecEnv :=
  let executables := accounts.filterMap fun acct => do
    let pd ← programDataOf acct
    if a.keys.contains pd then none
    let p ← bank.account pd
    pure (pd, p)
  { features := bank.features, sysvars := bank.sysvars, slot := bank.slot, executables
    epochStakes := bank.epochStakes
    heapSize := a.budget.heapSize
    lastBlockhash := bank.blockhashQueue.back?.getD (Bytes.zeros 32, 0)
    alpenglowMigrationSlot := Vote.migrationSlot bank.account }

/-- An admitted transaction pays its fee, loads its accounts and runs. -/
def executeAdmitted (bank : Bank) (tx : Txn) (a : Admitted) : Except Gap TxnOutcome :=
  let rent := a.rent
  let keys := a.keys
  let writable := a.writable
  let before := a.before
  let budget := a.budget
  let nonce := a.nonce
  -- Fee payer.
  let signatureFee := tx.signatureFee
  let priorityFee := budget.priorityFee
  let feePayer := before[0]?.getD emptyAccount
  match (if tx.isWritableInMessage 0 then validateFeePayer bank rent feePayer
            (min (signatureFee + priorityFee) (2 ^ 64 - 1)) else .error .accountNotFound) with
  | .error e =>
    -- SIMD-0290: an invalid payer on the blockhash path can yield an
    -- included no-op; durable nonce transactions still reject.
    if bank.features.active .relax_fee_payer_constraint && nonce.isNone then
      .ok (.noop a e)
    else .ok (.rejected e)
  | .ok feePayerLamports =>
    let paid : PaidTxn := { admitted := a, signatureFee, feePayerLamports }
    -- Loading.
    let start := a.instructionContext tx feePayerLamports
    let load := loadAccounts bank tx keys start.accounts budget.loadedAccountsDataSizeLimit
    match load.2 with
    | .error e =>
      -- SIMD-0191: failed loading after fee payment is a fees-only outcome,
      -- not an invalid block. SIMD-0186 determines the size to charge.
      let size :=
        if bank.features.active .define_ltds_fee_only_semantics then
          min load.1 budget.loadedAccountsDataSizeLimit
        else feePayer.data.size + (match nonce with
          | some n => if n.index ≠ 0 then (before[n.index]?.map (·.data.size)).getD 0 else 0
          | none => 0)
      .ok (.feesOnly paid size e)
    | .ok _ =>
      -- Execution.
      let env := a.executionEnv bank start.accounts
      let res := runInstructions env tx writable start budget.unitLimit 0 tx.instrs.size
      let ran : ExecutedTxn :=
        { paid with loadedDataSize := load.1, after := res.txn.accounts
                    cuLeft := res.cuLeft, returnData := res.txn.returnData }
      match res.status with
      | .gap g => .error g
      | .error (i, e) => .ok (.executed ran (some (.instructionError i e)))
      | .ok () =>
        match checkAfter bank rent keys writable before res.txn.accounts feePayerLamports with
        | .error e => .ok (.executed ran (some e))
        | .ok () => .ok (.executed ran none)

/-- Firedancer `fd_runtime_prepare_and_execute_txn`. -/
def executeTxn (bank : Bank) (tx : Txn) : Except Gap TxnOutcome :=
  match admitTxn bank tx with
  | .error e => .ok (.rejected e)
  | .ok a =>
    -- Status cache (Firedancer `fd_executor_check_status_cache`).
    if a.nonce.isNone && bank.alreadyProcessed tx then
      .ok (.rejected .alreadyProcessed)
    else executeAdmitted bank tx a

end Svm
