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
followed, for versioned transactions, by the keys loaded from address
lookup tables (all writable ones, then all read-only ones).
-/

namespace Svm

inductive TxnVersion where
  | legacy
  | v0
  | v1
  deriving DecidableEq, Repr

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

/-- The execution configuration a v1 transaction carries in place of
compute budget instructions. -/
structure V1Config where
  priorityFee : Option Nat := none
  computeUnitLimit : Option Nat := none
  loadedAccountsDataSizeLimit : Option Nat := none
  heapSize : Option Nat := none
  deriving DecidableEq

structure Txn where
  version : TxnVersion
  /-- Number of signatures; the first that many static keys are signers. -/
  numSignatures : Nat
  numReadonlySigned : Nat
  numReadonlyUnsigned : Nat
  staticKeys : Array Pubkey
  recentBlockhash : ByteArray
  instrs : Array CompiledInstr
  lookups : Array TableLookup := #[]
  v1 : V1Config := {}
  deriving DecidableEq

namespace Txn

/-- Number of accounts loaded from lookup tables as writable. -/
def numLookupWritable (tx : Txn) : Nat := tx.lookups.foldl (· + ·.writable.size) 0

/-- Firedancer `fd_txn_is_signer`. -/
def isSigner (tx : Txn) (idx : Nat) : Bool := idx < tx.numSignatures

/-- Firedancer `fd_txn_is_writable`: what the message itself says. -/
def isWritableInMessage (tx : Txn) (idx : Nat) : Bool :=
  let n := tx.staticKeys.size
  if tx.version = .v0 && idx ≥ n then idx < n + tx.numLookupWritable
  else idx < tx.numSignatures - tx.numReadonlySigned
    || (idx ≥ tx.numSignatures && idx < n - tx.numReadonlyUnsigned)

end Txn

/-- SIMD-0105: keys no transaction can write. This is the active reserved set
for the model's mainnet baseline, rather than a history of additions. Builtin programs and sysvars
(Firedancer's active and pending reserved key lists; all of them apply). -/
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
