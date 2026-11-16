import Svm.Spec.Runtime.Ids
import Svm.Spec.Runtime.InstrError
import Svm.Spec.Features
import Svm.Spec.Sbpf.Memory

/-!
# Accounts and the transaction / instruction context

Models: Firedancer `fd_acc_t`, `fd_txn_out_t` (the account table of a
transaction), `fd_instr_info_t` (`src/flamenco/runtime/info/fd_instr_info.h`)
and the instruction stack and trace of `fd_runtime_t`.
Agave: `solana-transaction-context` (`TransactionContext`,
`InstructionContext`, `InstructionAccount`).
-/

namespace Svm

/-- `MAX_PERMITTED_DATA_LENGTH` (10 MiB). -/
def maxPermittedDataLength : Nat := 10 * 1024 * 1024

/-- `MAX_PERMITTED_DATA_INCREASE`: growth allowed per account per
instruction. -/
def maxPermittedDataIncrease : Nat := 10240

/-- `FD_TXN_INSTR_ACCT_MAX`. -/
def maxInstrAccounts : Nat := 255

/-- Programs verifying signatures in instruction data
(`fd_executor_lookup_native_precompile_program`). -/
def precompiles : List Pubkey :=
  [Pubkey.ed25519Precompile, Pubkey.secp256k1Precompile, Pubkey.secp256r1Precompile]

/-- The loaders that execute sBPF programs. -/
def bpfLoaders : List Pubkey :=
  [Pubkey.bpfLoaderDeprecated, Pubkey.bpfLoader, Pubkey.bpfLoaderUpgradeable]

structure Account where
  lamports : Nat
  data : ByteArray
  owner : Pubkey
  executable : Bool
  deriving Inhabited

/-- An account as referenced by an instruction. -/
structure InstrAccount where
  /-- Index into the transaction's account table. -/
  indexInTxn : Nat
  /-- For an invoked instruction: index of the account among the caller's
  instruction accounts. -/
  indexInCaller : Nat
  isWritable : Bool
  isSigner : Bool
  deriving Inhabited

structure InstrInfo where
  /-- Index of the program account in the transaction's account table. -/
  programIdx : Nat
  accounts : Array InstrAccount
  data : ByteArray

/-- Program return data: the program that set it and the bytes. -/
structure ReturnData where
  programId : Pubkey := Pubkey.zero
  data : ByteArray := ByteArray.empty

/-- `FD_MAX_INSTRUCTION_TRACE_LENGTH`: instructions (top-level and CPI) a
transaction may start. -/
def maxInstructionTraceLength : Nat := 64

/-- `FD_MAX_INSTRUCTION_STACK_DEPTH`: a top-level instruction and four
nested invocations. -/
def maxInstructionStackDepth : Nat := 5

/-- An instruction on the instruction stack. -/
structure InstrFrame where
  instr : InstrInfo
  /-- Sum of the lamports of its accounts when it was pushed. -/
  startLamports : Nat

/-- An entry of the instruction trace. -/
structure TraceEntry where
  instr : InstrInfo
  /-- 1 for a top-level instruction. -/
  stackHeight : Nat

/-- The account table and running state of one transaction. -/
structure TxnCtx where
  keys : Array Pubkey
  accounts : Array Account
  /-- Net account data growth so far in this transaction, in bytes. -/
  resizeDelta : Int := 0
  returnData : ReturnData := {}
  /-- Instruction stack, innermost first. -/
  stack : List InstrFrame := []
  /-- Every instruction started so far, in order. -/
  trace : Array TraceEntry := #[]
  /-- Index of the current top-level instruction. -/
  currentIdx : Nat := 0
  /-- Data of each top-level instruction of the transaction (what the
  precompiles can refer to). -/
  txnInstrData : Array ByteArray := #[]

namespace TxnCtx

/-- Key of the program an instruction invokes. -/
def programKey? (t : TxnCtx) (instr : InstrInfo) : Option Pubkey := t.keys[instr.programIdx]?

/-- The account an instruction account refers to. -/
def instrAccount? (t : TxnCtx) (instr : InstrInfo) (i : Nat) : Option Account :=
  instr.accounts[i]?.bind fun a => t.accounts[a.indexInTxn]?

/-- Pushing an instruction stores the index of the current top-level
instruction in the last two bytes of the instructions sysvar, if the
transaction loads it (Firedancer
`fd_sysvar_instructions_update_current_instr_idx`). -/
def markCurrentInstr (t : TxnCtx) (idx : Nat) : TxnCtx :=
  match t.keys.findIdx? (· = Pubkey.sysvarInstructions) with
  | none => t
  | some i =>
    match t.accounts[i]? with
    | none => t
    | some a =>
      if a.data.size < 2 then t
      else
        let a' : Account := { a with data := storeLE a.data (a.data.size - 2) (idx % 65536) 2 }
        { t with accounts := t.accounts.set! i a' }

/-- Firedancer `fd_borrowed_account_can_data_be_changed`: the account is
writable in the instruction and owned by the invoked program. -/
def canDataBeChanged (t : TxnCtx) (instr : InstrInfo) (i : Nat) : Except InstrError Unit :=
  match instr.accounts[i]?, t.instrAccount? instr i, t.programKey? instr with
  | some ia, some acc, some prog =>
    if !ia.isWritable then .error .readonlyDataModified
    else if acc.owner ≠ prog then .error .externalAccountDataModified
    else .ok ()
  | some ia, _, _ => if !ia.isWritable then .error .readonlyDataModified
                     else .error .externalAccountDataModified
  | none, _, _ => .error .readonlyDataModified

end TxnCtx
end Svm
