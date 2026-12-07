import Svm.Spec.Runtime.Context

/-!
# Transactions

A transaction as the runtime sees it after parsing: who signed, which
accounts it names and with what privileges, and its instructions.

Models: Firedancer `fd_txn_t` (`src/ballet/txn/fd_txn.h`),
`fd_runtime_account_is_writable_idx` (`src/flamenco/runtime/fd_runtime.c`),
the reserved key lists (`fd_system_ids.c`).
Agave: `solana-message` (`SanitizedMessage`, `is_writable`),
`ReservedAccountKeys`.

Account indices refer to the transaction's account list: the static keys
followed, for v0 transactions, by the keys loaded from address
lookup tables (all writable ones, then all read-only ones).
-/

namespace Svm

/-- An instruction as compiled into a transaction: indices into the
transaction's account list. -/
structure CompiledInstr where
  programIdx : Nat
  accounts : Array Nat
  data : ByteArray
  deriving Inhabited, DecidableEq

/-- A reference to an address lookup table: indices of the entries to load
as writable and as read-only accounts. -/
structure TableLookup where
  key : Pubkey
  writable : Array Nat
  readonly : Array Nat
  deriving DecidableEq

/-- `FD_TXN_MTU`: the largest serialized transaction, which only the v1
format (SIMD-0385) may reach. -/
def txnMtu : Nat := 4096

/-- `FD_TXN_MTU_V0` (Agave `PACKET_DATA_SIZE`): the largest legacy or v0
transaction.  Native programs decode at most this much instruction data. -/
def txnMtuV0 : Nat := 1232

/-- `FD_VM_HEAP_DEFAULT`: the heap of a transaction that requests none. -/
def heapDefault : Nat := 32 * 1024

/-- A heap a transaction may request: 32 to 256 KiB, in whole KiB.  Firedancer
`sanitize_requested_heap_size` for compute budget instructions; the v1 header
parser checks the same bounds (`FD_TXN_V1_{MIN,MAX}_HEAP_SZ`). -/
def heapSizeValid (n : Nat) : Bool := 32 * 1024 ≤ n && n ≤ 256 * 1024 && n % 1024 == 0

/-- The execution configuration a v1 transaction carries in place of
compute budget instructions. -/
structure V1Config where
  priorityFee : Option Nat := none
  computeUnitLimit : Option Nat := none
  loadedAccountsDataSizeLimit : Option Nat := none
  heapSize : Option Nat := none
  deriving DecidableEq

/-- The data specific to each transaction message format. -/
inductive MessageFormat where
  | legacy
  | v0 (lookups : Array TableLookup)
  | v1 (config : V1Config)
  deriving DecidableEq

def MessageFormat.isV0 (format : MessageFormat) : Bool := format matches .v0 _
def MessageFormat.isV1 (format : MessageFormat) : Bool := format matches .v1 _

/-- The message fields shared by all three wire formats. -/
structure MessageBody where
  /-- Number of signatures; the first that many static keys are signers. -/
  numSignatures : Nat
  numReadonlySigned : Nat
  numReadonlyUnsigned : Nat
  staticKeys : Array Pubkey
  recentBlockhash : ByteArray
  instrs : Array CompiledInstr
  deriving DecidableEq

structure Txn extends MessageBody where
  format : MessageFormat
  deriving DecidableEq

namespace Txn

/-- The address tables named by the message. Only v0 can name any. -/
def lookups (tx : Txn) : Array TableLookup :=
  match tx.format with
  | .v0 tables => tables
  | .legacy | .v1 _ => #[]

/-- Number of static and looked-up account keys in the message. -/
def numAccountKeys (tx : Txn) : Nat :=
  tx.lookups.foldl (fun n l => n + l.writable.size + l.readonly.size) tx.staticKeys.size

/-- Number of accounts loaded from lookup tables as writable. -/
def numLookupWritable (tx : Txn) : Nat := tx.lookups.foldl (· + ·.writable.size) 0

/-- Firedancer `fd_txn_is_signer`. -/
def isSigner (tx : Txn) (idx : Nat) : Bool := idx < tx.numSignatures

/-- Firedancer `fd_txn_is_writable`: what the message itself says. -/
def isWritableInMessage (tx : Txn) (idx : Nat) : Bool :=
  let n := tx.staticKeys.size
  if tx.format.isV0 && idx ≥ n then idx < n + tx.numLookupWritable
  else idx < tx.numSignatures - tx.numReadonlySigned
    || (idx ≥ tx.numSignatures && idx < n - tx.numReadonlyUnsigned)

end Txn

/-- SIMD-0105: demote write locks on reserved programs and sysvars.
All entries of Firedancer's reserved lists apply at the model's baseline;
this list does not reconstruct the historical order of reservation. -/
def reservedKeys : List Pubkey :=
  [ Pubkey.bpfLoader, Pubkey.bpfLoaderDeprecated, Pubkey.bpfLoaderUpgradeable,
    Pubkey.configProgram, Pubkey.featureProgram, Pubkey.stakeConfig, Pubkey.stakeProgram,
    Pubkey.systemProgram, Pubkey.voteProgram, Pubkey.sysvarClock, Pubkey.sysvarEpochSchedule,
    Pubkey.sysvarFees, Pubkey.sysvarInstructions, Pubkey.sysvarRecentBlockhashes,
    Pubkey.sysvarRent, Pubkey.sysvarRewards, Pubkey.sysvarSlotHashes, Pubkey.sysvarSlotHistory,
    Pubkey.sysvarStakeHistory, Pubkey.nativeLoader, Pubkey.secp256r1Precompile,
    Pubkey.addressLookupTableProgram, Pubkey.computeBudgetProgram, Pubkey.ed25519Precompile,
    Pubkey.loaderV4, Pubkey.secp256k1Precompile, Pubkey.zkElGamalProofProgram,
    Pubkey.zkTokenProofProgram, Pubkey.sysvarEpochRewards, Pubkey.sysvarLastRestartSlot,
    Pubkey.sysvarOwner ]

/-- Firedancer `fd_runtime_account_is_writable_idx`: an account is writable
in a transaction if the message says so, its key is not reserved, and it is
not the program of an instruction (unless the transaction names the
upgradeable loader, which needs to write programs).  `keys` is the full
account list. -/
def Txn.isWritable (tx : Txn) (keys : Array Pubkey) (idx : Nat) : Bool :=
  tx.isWritableInMessage idx
  && !((keys[idx]?.map reservedKeys.contains).getD false)
  && !(tx.instrs.any (·.programIdx == idx) && !keys.contains Pubkey.bpfLoaderUpgradeable)

end Svm
