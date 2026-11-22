import Svm.Spec.Runtime.Context

/-!
# Account modification rules

What an instruction may do to the accounts it references.  Models
Firedancer `fd_borrowed_account_set_{lamports,owner,data_from_slice,
data_length}` and `fd_borrowed_account_can_data_be_{changed,resized}`
(`src/flamenco/runtime/fd_borrowed_account.{c,h}`).
Agave: `solana-transaction-context` (`BorrowedInstructionAccount`).

These rules are the core of Solana's account security model:

* only the owning program may decrease an account's lamports or change its
  data, size or owner, and only through a writable reference;
* a new owner may only be assigned to zero-initialised data;
* data may grow by at most `MAX_PERMITTED_DATA_INCREASE` per instruction
  (enforced by the loader) and the transaction's total growth is bounded.

Here `i` is an index into the instruction's account list.
-/

namespace Svm

/-- `MAX_PERMITTED_ACCOUNT_DATA_ALLOCS_PER_TXN` (20 MiB). -/
def maxAccountDataAllocsPerTxn : Int := 10 * 2 ^ 21

namespace TxnCtx

/-- Transaction index and current state of instruction account `i`. -/
def instrAcct? (t : TxnCtx) (instr : InstrInfo) (i : Nat) : Option (Nat × Account) :=
  instr.accounts[i]?.bind fun a => (t.accounts[a.indexInTxn]?).map (a.indexInTxn, ·)

def isWritableIdx (instr : InstrInfo) (i : Nat) : Bool :=
  (instr.accounts[i]?.map (·.isWritable)).getD false

def isSignerIdx (instr : InstrInfo) (i : Nat) : Bool :=
  (instr.accounts[i]?.map (·.isSigner)).getD false

/-- Firedancer `fd_borrowed_account_is_owned_by_current_program`. -/
def isOwnedByCurrentProgram (t : TxnCtx) (instr : InstrInfo) (i : Nat) : Bool :=
  match t.instrAcct? instr i, t.programKey? instr with
  | some (_, a), some k => a.owner = k
  | _, _ => false

def setAccount (t : TxnCtx) (idx : Nat) (a : Account) : TxnCtx :=
  { t with accounts := t.accounts.set! idx a }

/-- Privileged runtime write, not a program borrow:
`fd_sysvar_instructions_update_current_instr_idx` writes only the last
two bytes of the instructions sysvar, even though it is read-only. -/
def markCurrentInstr (t : TxnCtx) (idx : Nat) : TxnCtx :=
  match t.keys.findIdx? (· = Pubkey.sysvarInstructions) with
  | none => t
  | some i =>
    match t.accounts[i]? with
    | none => t
    | some a =>
      if a.data.size < 2 then t
      else t.setAccount i { a with data := storeLE a.data (a.data.size - 2) (idx % 65536) 2 }

/-- Mutably borrow an existing byte range. Unlike `setDataFromSlice`,
this cannot resize the account or consume any growth budget. -/
def writeDataAt (t : TxnCtx) (instr : InstrInfo) (i off : Nat) (bytes : ByteArray) : Except InstrError TxnCtx := do
  t.canDataBeChanged instr i
  let some (idx, a) := t.instrAcct? instr i | throw .missingAccount
  if off + bytes.size > a.data.size then throw .accountDataTooSmall
  return t.setAccount idx {a with data := bytes.copySlice 0 a.data off bytes.size}

/-- `fd_borrowed_account_set_executable`, including the rent check before
ownership/writability and before the unchanged-flag fast path. -/
def setExecutable (t : TxnCtx) (instr : InstrInfo) (i : Nat) (minimum : Nat → Nat) (flag : Bool) :
    Except InstrError TxnCtx := do
  let some (idx, a) := t.instrAcct? instr i | throw .missingAccount
  if a.lamports < minimum a.data.size then throw .executableAccountNotRentExempt
  if !t.isOwnedByCurrentProgram instr i || !isWritableIdx instr i then throw .executableModified
  if a.executable == flag then return t
  return t.setAccount idx {a with executable := flag}

/-- Synchronize a writable VM data region. Direct mappings carry bytes;
copied mappings carry only growth here (deserialization handles bytes).
The VM already accounted for this growth. Recheck the *current* borrow:
a callee can have changed the owner since the region was serialized. -/
def syncMappedData (t : TxnCtx) (instr : InstrInfo) (i : Nat) (direct : Bool) (r : InputRegion) : TxnCtx :=
  if r.writable && (t.canDataBeChanged instr i).isOk then
    match t.instrAcct? instr i with
    | some (idx, a) =>
      if direct then t.setAccount idx {a with data := r.data}
      else if r.data.size > a.data.size then
        t.setAccount idx {a with data := a.data ++ ByteArray.mk (Array.replicate (r.data.size - a.data.size) 0)}
      else t
    | none => t
  else t

/-- Firedancer `fd_borrowed_account_set_lamports`. -/
def setLamports (t : TxnCtx) (instr : InstrInfo) (i : Nat) (lamports : Nat) :
    Except InstrError TxnCtx := do
  let some (idx, a) := t.instrAcct? instr i | throw .missingAccount
  if !t.isOwnedByCurrentProgram instr i && lamports < a.lamports then
    throw .externalAccountLamportSpend
  if !isWritableIdx instr i then throw .readonlyLamportChange
  if a.lamports = lamports then return t
  return t.setAccount idx { a with lamports }

/-- Firedancer `fd_borrowed_account_can_data_be_resized`. -/
def canDataBeResized (t : TxnCtx) (instr : InstrInfo) (i : Nat) (newLen : Nat) :
    Except InstrError Unit := do
  let some (_, a) := t.instrAcct? instr i | throw .missingAccount
  if newLen > maxPermittedDataLength then throw .invalidRealloc
  if t.resizeDelta + ((newLen : Int) - a.data.size) > maxAccountDataAllocsPerTxn then
    throw .maxAccountsDataAllocationsExceeded
  t.canDataBeChanged instr i

/-- Firedancer `fd_borrowed_account_set_data_from_slice`. -/
def setDataFromSlice (t : TxnCtx) (instr : InstrInfo) (i : Nat) (data : ByteArray) :
    Except InstrError TxnCtx := do
  t.canDataBeResized instr i data.size
  let some (idx, a) := t.instrAcct? instr i | throw .missingAccount
  let t := { t with resizeDelta := t.resizeDelta + ((data.size : Int) - a.data.size) }
  return t.setAccount idx { a with data }

/-- Firedancer `fd_borrowed_account_set_data_length`: truncate or extend with
zeros. -/
def setDataLength (t : TxnCtx) (instr : InstrInfo) (i : Nat) (newLen : Nat) :
    Except InstrError TxnCtx := do
  t.canDataBeResized instr i newLen
  let some (idx, a) := t.instrAcct? instr i | throw .missingAccount
  if a.data.size = newLen then return t
  let t := { t with resizeDelta := t.resizeDelta + ((newLen : Int) - a.data.size) }
  let data := a.data.extract 0 newLen ++ ByteArray.mk (Array.replicate (newLen - a.data.size) 0)
  return t.setAccount idx { a with data }

/-- Firedancer `fd_borrowed_account_set_owner`. -/
def setOwner (t : TxnCtx) (instr : InstrInfo) (i : Nat) (owner : Pubkey) :
    Except InstrError TxnCtx := do
  let some (idx, a) := t.instrAcct? instr i | throw .missingAccount
  if !t.isOwnedByCurrentProgram instr i then throw .modifiedProgramId
  if !isWritableIdx instr i then throw .modifiedProgramId
  if a.data.data.any (· ≠ 0) then throw .modifiedProgramId
  if a.owner = owner then return t
  return t.setAccount idx { a with owner }

/-- Sum of the lamports of the distinct accounts an instruction references
(Firedancer `fd_instr_info_sum_account_lamports`). -/
def instrLamports (t : TxnCtx) (instr : InstrInfo) : Nat := Id.run do
  let mut seen : Array Nat := #[]
  let mut sum := 0
  for ia in instr.accounts do
    if seen.contains ia.indexInTxn then continue
    seen := seen.push ia.indexInTxn
    sum := sum + ((t.accounts[ia.indexInTxn]?.map (·.lamports)).getD 0)
  return sum

end TxnCtx
end Svm
