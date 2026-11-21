import Svm.Spec.Runtime.ProgramLoad
import Svm.Spec.Runtime.Invoke
import Svm.Spec.Runtime.Sysvar
import Svm.Spec.Program.System
import Svm.Spec.Syscall.Pda

/-!
# Upgradeable BPF loader: program management

Models: Firedancer `process_loader_upgradeable_instruction`,
`common_extend_program`, `common_close_account`, `fd_deploy_program`
(`src/flamenco/runtime/program/fd_bpf_loader_program.c`).
Agave: `programs/bpf_loader/src/lib.rs`
(`process_loader_upgradeable_instruction`).

An upgradeable program is a *program account* naming a *program-data
account* (header: deployment slot and upgrade authority; then the ELF).
New code is first written to a *buffer account* and then deployed or
swapped in:

    InitializeBuffer, Write          fill a buffer
    DeployWithMaxDataLen             buffer -> new program + program data
    Upgrade                          buffer -> existing program data
    SetAuthority(Checked)            change or drop an authority
    Close                            reclaim a buffer or a program
    ExtendProgram                    grow the program data

A program deployed, upgraded or extended in a slot records that slot in its
program data and is not executable until the next slot (see
`bpfLoaderExecute`).

Account changes made before a failure persist, as in Firedancer; the
transaction discards them.
-/

namespace Svm.LoaderV3

/-- `UpgradeableLoaderState::size_of_uninitialized()`. -/
def sizeOfUninitialized : Nat := 4
/-- `UpgradeableLoaderState::size_of_program()`. -/
def sizeOfProgram : Nat := 36
/-- `UpgradeableLoaderState::size_of_buffer_metadata()`. -/
def bufferMetadataSize : Nat := 37
/-- `MINIMUM_EXTEND_PROGRAM_BYTES`. -/
def minimumExtendProgramBytes : Nat := 10240

def u64Max : Nat := 2 ^ 64 - 1
def satAdd (a b : Nat) : Nat := min (a + b) u64Max

inductive Instruction where
  | initializeBuffer
  | write (offset : Nat) (bytes : ByteArray)
  | deployWithMaxDataLen (maxDataLen : Nat)
  | upgrade
  | setAuthority
  | close
  | extendProgram (additionalBytes : Nat)
  | setAuthorityChecked
  | migrate
  | extendProgramChecked (additionalBytes : Nat)

/-- Firedancer `fd_bpf_instruction_decode` (bincode
`UpgradeableLoaderInstruction`); trailing bytes are ignored.  Without
SIMD-0648 (`unbound_loader_v3_instruction_data`) only the first `PACKET_DATA_SIZE`
bytes are decoded. -/
def decode (unbound : Bool) (data : ByteArray) : Option Instruction := do
  let r : Bincode.Rd := { b := if unbound then data else data.extract 0 System.packetDataSize }
  let (tag, r) ← r.u32
  match tag with
  | 0 => return .initializeBuffer
  | 1 =>
    let (offset, r) ← r.u32
    let (n, r) ← r.u64
    let (bytes, _) ← r.take n
    return .write offset bytes
  | 2 => let (n, _) ← r.u64; return .deployWithMaxDataLen n
  | 3 => return .upgrade
  | 4 => return .setAuthority
  | 5 => return .close
  | 6 => let (n, _) ← r.u32; return .extendProgram n
  | 7 => return .setAuthorityChecked
  | 8 => return .migrate
  | 9 => let (n, _) ← r.u32; return .extendProgramChecked n
  | _ => none

def le (n bytes : Nat) : ByteArray := storeLE (ByteArray.mk (Array.replicate bytes 0)) 0 n bytes

def encodeOptKey : Option Pubkey → ByteArray
  | none => ByteArray.mk #[0]
  | some k => ByteArray.mk #[1] ++ k.bytes

/-- Firedancer `fd_bpf_state_encode`. -/
def encodeState : LoaderState → ByteArray
  | .uninitialized => le 0 4
  | .buffer auth => le 1 4 ++ encodeOptKey auth
  | .program pd => le 2 4 ++ pd.bytes
  | .programData slot auth => le 3 4 ++ le slot 8 ++ encodeOptKey auth

/-- What the loader reads besides its accounts. -/
structure Env where
  features : FeatureSet
  slot : Nat := 0
  sysvars : SysvarCache
  /-- Executes the system program instructions the loader invokes. -/
  invoke : Invoker

/-- Accounts and compute units reached before success or failure. -/
structure St where
  txn : TxnCtx
  cu : Nat

abbrev M := ExceptT (Halt InstrError) (StateM St)

private abbrev fail {α} (e : InstrError) : M α := throw (.failed e)

section
variable (instr : InstrInfo)

def upd (f : TxnCtx → Except InstrError TxnCtx) : M Unit := do
  match f (← get).txn with
  | .ok t => modify fun s => { s with txn := t }
  | .error e => fail e

/-- Firedancer `fd_exec_instr_ctx_get_key_of_account_at_index`. -/
def keyAt (i : Nat) : M Pubkey := do
  let some ia := instr.accounts[i]? | fail .missingAccount
  let some k := (← get).txn.keys[ia.indexInTxn]? | fail .missingAccount
  return k

def acctAt (i : Nat) : M Account := do
  let some (_, a) := (← get).txn.instrAcct? instr i | fail .missingAccount
  return a

/-- Firedancer `fd_exec_instr_ctx_check_num_insn_accounts`. -/
def requireAccts (n : Nat) : M Unit := do
  if instr.accounts.size < n then fail .missingAccount

/-- The account must have signed (Firedancer `fd_instr_acc_is_signer_idx`
and the error its callers raise). -/
def requireSigner (i : Nat) : M Unit := do
  let some ia := instr.accounts[i]? | fail .missingAccount
  if !ia.isSigner then fail .missingRequiredSignature

def isWritable (i : Nat) : Bool := TxnCtx.isWritableIdx instr i

/-- The loader holds account `i` borrowed and now borrows account `j`: they
must be different accounts (Firedancer's borrow counts; Agave's `RefCell`
borrows). -/
def requireDistinct (i j : Nat) : M Unit := do
  if (instr.accounts[i]?.map (·.indexInTxn)) = (instr.accounts[j]?.map (·.indexInTxn)) then
    fail .accountBorrowFailed

/-- Firedancer `fd_bpf_loader_program_get_state`. -/
def stateOf (i : Nat) : M LoaderState := do
  match LoaderState.decode (← acctAt instr i).data with
  | some s => pure s
  | none => fail .invalidAccountData

/-- Firedancer `fd_borrowed_account_get_data_mut`: the data may be written. -/
def requireDataMut (i : Nat) : M Unit := do
  match (← get).txn.canDataBeChanged instr i with
  | .ok () => pure ()
  | .error e => fail e

/-- Overwrite account data at `off`; the range must exist. -/
def writeData (i off : Nat) (bytes : ByteArray) : M Unit := do
  let some (idx, a) := (← get).txn.instrAcct? instr i | fail .missingAccount
  modify fun s =>
    { s with txn := s.txn.setAccount idx { a with data := bytes.copySlice 0 a.data off bytes.size } }

/-- Firedancer `fd_bpf_loader_v3_program_set_state`: the encoded state
replaces the start of the data. -/
def setState (i : Nat) (st : LoaderState) : M Unit := do
  let enc := encodeState st
  requireDataMut instr i
  if enc.size > (← acctAt instr i).data.size then fail .accountDataTooSmall
  writeData instr i 0 enc

def setLamports (i lamports : Nat) : M Unit := upd (·.setLamports instr i lamports)

/-- Firedancer `fd_borrowed_account_checked_add_lamports`. -/
def checkedAddLamports (i amt : Nat) : M Unit := do
  let a ← acctAt instr i
  if a.lamports + amt > u64Max then fail .arithmeticOverflow
  setLamports instr i (a.lamports + amt)

def setDataLength (i n : Nat) : M Unit := upd (·.setDataLength instr i n)

/-- Firedancer `fd_sysvar_instr_acct_check`. -/
def requireSysvarAccount (i : Nat) (id : Pubkey) : M Unit := do
  let some ia := instr.accounts[i]? | fail .missingAccount
  if (← get).txn.keys[ia.indexInTxn]? ≠ some id then fail .invalidArgument

def rentOf (env : Env) : M ByteArray := do
  let some r := env.sysvars.rent | fail .unsupportedSysvar
  return r

def clockSlot (env : Env) : M Nat := do
  let some c := env.sysvars.clock | fail .unsupportedSysvar
  return loadLE c 0 8

/-- Firedancer `fd_borrowed_account_set_executable`. -/
def setExecutable (env : Env) (i : Nat) : M Unit := do
  let some (idx, a) := (← get).txn.instrAcct? instr i | fail .missingAccount
  if a.lamports < rentExemptMinimum (← rentOf env) a.data.size then
    fail .executableAccountNotRentExempt
  if !(← get).txn.isOwnedByCurrentProgram instr i || !isWritable instr i then
    fail .executableModified
  if !a.executable then
    modify fun s => { s with txn := s.txn.setAccount idx { a with executable := true } }

/-- Firedancer `fd_native_cpi_native_invoke`: the loader invokes the system
program on some of its accounts, signing for `signers`. -/
def invokeSystem (env : Env) (data : ByteArray) (metas : Array CpiMeta)
    (signers : Array ByteArray) : M Unit := do
  let s ← get
  let ci : CpiInstr := { programId := Pubkey.systemProgram, metas, data }
  match prepareInstruction s.txn instr ci signers with
  | .error e => fail e
  | .ok callee =>
    let t := { s.txn with
      trace := s.txn.trace.push { instr := callee, stackHeight := s.txn.stackHeight + 1 } }
    let o := env.invoke t callee s.cu
    set { s with txn := o.txn, cu := o.cu }
    match o.result with
    | .gap g => throw (.gap g)
    | .error e => fail e
    | .ok () => pure ()

/-- Firedancer `fd_deploy_program`: the ELF must load under deployment
rules and pass the verifier. -/
def deployProgram (env : Env) (elf : ByteArray) (requireV3 : Bool) : M Unit := do
  let next := {env.features with active := fun g => env.features.active g ||
    (env.features.activationSlot g == env.slot+1 && env.slot+1 < u64Max)}
  if !deployable next elf requireV3 env.features then fail .invalidAccountData

/-- The program-data address of a program: derived from the program's key
under the loader's id (Firedancer `fd_pubkey_find_program_address`). -/
def programDataAddress (loader program : Pubkey) : Option ByteArray :=
  (List.range 255).findSome? fun i =>
    derivePda loader.bytes #[program.bytes] (some (UInt8.ofNat (255 - i)))

/-- Buffer checks shared by deploy and upgrade: writable, owned by the
loader, a buffer whose authority is `authority` and has signed. -/
def checkBuffer (i authIdx : Nat) (loader authority : Pubkey) : M Unit := do
  if !isWritable instr i then fail .invalidArgument
  if (← acctAt instr i).owner ≠ loader then fail .incorrectProgramId
  match ← stateOf instr i with
  | .buffer auth =>
    if auth ≠ some authority then fail .incorrectAuthority
    requireSigner instr authIdx
  | _ => fail .invalidArgument

def initializeBuffer : M Unit := do
  requireAccts instr 2
  match ← stateOf instr 0 with
  | .uninitialized => pure ()
  | _ => fail .accountAlreadyInitialized
  setState instr 0 (.buffer (some (← keyAt instr 1)))

def write (offset : Nat) (bytes : ByteArray) : M Unit := do
  requireAccts instr 2
  match ← stateOf instr 0 with
  | .buffer none => fail .immutable
  | .buffer (some auth) =>
    if auth ≠ (← keyAt instr 1) then fail .incorrectAuthority
    requireSigner instr 1
  | _ => fail .invalidAccountData
  let off := satAdd bufferMetadataSize offset
  requireDataMut instr 0
  if (← acctAt instr 0).data.size < satAdd off bytes.size then fail .accountDataTooSmall
  writeData instr 0 off bytes

def deployWithMaxDataLen (env : Env) (loader : Pubkey) (maxDataLen : Nat) : M Unit := do
  requireAccts instr 4
  let payer ← keyAt instr 0
  let programData ← keyAt instr 1
  requireSysvarAccount instr 4 Pubkey.sysvarRent
  let rent ← rentOf env
  requireSysvarAccount instr 5 Pubkey.sysvarClock
  let slot ← clockSlot env
  requireAccts instr 8
  let authority ← keyAt instr 7
  -- The program account: uninitialized, large enough, rent exempt.
  let prog ← acctAt instr 2
  match ← stateOf instr 2 with
  | .uninitialized => pure ()
  | _ => fail .accountAlreadyInitialized
  if prog.data.size < sizeOfProgram then fail .accountDataTooSmall
  if prog.lamports < rentExemptMinimum rent prog.data.size then
    fail .executableAccountNotRentExempt
  let program ← keyAt instr 2
  -- The buffer.
  checkBuffer instr 3 7 loader authority
  let buffer ← keyAt instr 3
  let bufLen := (← acctAt instr 3).data.size
  let elfLen := bufLen - bufferMetadataSize
  let programDataLen := satAdd programdataMetadataSize maxDataLen
  if bufLen < bufferMetadataSize || elfLen = 0 then fail .invalidAccountData
  if maxDataLen < elfLen then fail .accountDataTooSmall
  if programDataLen > maxPermittedDataLength then fail .invalidArgument
  -- The program-data account must be the program's derived address.
  let some derived := programDataAddress loader program | fail (.custom 0)
  if derived ≠ programData.bytes then fail .invalidArgument
  -- Drain the buffer into the payer, then have the system program create
  -- the program-data account, signing for its derived address.
  requireDistinct instr 0 3
  checkedAddLamports instr 0 (← acctAt instr 3).lamports
  setLamports instr 3 0
  let signerWritable (key : Pubkey) : CpiMeta := { key, isWritable := true, isSigner := true }
  let (data, metas) ←
    -- SIMD-0684 uses SIMD-0312's prefunded creation path for ProgramData;
    -- the payer supplies only the missing rent-exempt balance.
    if env.features.active .loader_v3_allow_prefunded_programdata then do
      let topUp := rentExemptMinimum rent programDataLen - (← acctAt instr 1).lamports
      pure (le 13 4 ++ le topUp 8 ++ le programDataLen 8 ++ loader.bytes,
            #[signerWritable programData] ++ (if topUp > 0 then #[signerWritable payer] else #[]))
    else
      pure (le 0 4 ++ le (max 1 (rentExemptMinimum rent programDataLen)) 8 ++ le programDataLen 8
              ++ loader.bytes,
            #[signerWritable payer, signerWritable programData])
  invokeSystem instr env data (metas.push { key := buffer, isWritable := true, isSigner := false })
    #[derived]
  -- Verify the new code.
  let buf ← acctAt instr 3
  if bufferMetadataSize > buf.data.size then fail .accountDataTooSmall
  deployProgram env (buf.data.extract bufferMetadataSize (bufferMetadataSize + elfLen))
    (env.features.active .disable_sbpf_v0_v1_v2_deployment)
  -- Fill the program-data account and shrink the buffer to its header.
  setState instr 1 (.programData slot (some authority))
  if programdataMetadataSize + elfLen > (← acctAt instr 1).data.size then
    fail .accountDataTooSmall
  requireDataMut instr 1
  requireDistinct instr 1 3
  let buf ← acctAt instr 3
  if bufferMetadataSize > buf.data.size then fail .accountDataTooSmall
  writeData instr 1 programdataMetadataSize
    (buf.data.extract bufferMetadataSize (bufferMetadataSize + elfLen))
  setDataLength instr 3 bufferMetadataSize
  -- The program account now names its program data and is executable.
  setState instr 2 (.program programData)
  setExecutable instr env 2

def upgrade (env : Env) (loader : Pubkey) : M Unit := do
  requireAccts instr 3
  let programData ← keyAt instr 0
  requireSysvarAccount instr 4 Pubkey.sysvarRent
  let rent ← rentOf env
  requireSysvarAccount instr 5 Pubkey.sysvarClock
  let slot ← clockSlot env
  requireAccts instr 7
  let authority ← keyAt instr 6
  -- The program account must name this program-data account.
  if !isWritable instr 1 then fail .invalidArgument
  if (← acctAt instr 1).owner ≠ loader then fail .incorrectProgramId
  match ← stateOf instr 1 with
  | .program pd => if pd ≠ programData then fail .invalidArgument
  | _ => fail .invalidAccountData
  -- The buffer.
  checkBuffer instr 2 6 loader authority
  let buf ← acctAt instr 2
  let elfLen := buf.data.size - bufferMetadataSize
  if buf.data.size < bufferMetadataSize || elfLen = 0 then fail .invalidAccountData
  -- The program-data account: its new size and balance, and the authority.
  let pd ← acctAt instr 0
  let programDataLen ←
    -- SIMD-0433: on upgrade the ProgramData allocation follows the new ELF
    -- length (plus metadata); the old allocation is not a lower bound.
    if env.features.active .loader_v3_set_program_data_to_elf_length then do
      let n := satAdd programdataMetadataSize elfLen
      if n > maxPermittedDataLength then fail .invalidAccountData
      pure n
    else do
      if pd.data.size < satAdd programdataMetadataSize elfLen then fail .accountDataTooSmall
      pure pd.data.size
  let required := max 1 (rentExemptMinimum rent programDataLen)
  if satAdd pd.lamports buf.lamports < required then fail .insufficientFunds
  match ← stateOf instr 0 with
  | .programData deployedAt auth =>
    if slot = deployedAt then fail .invalidArgument
    let some auth := auth | fail .immutable
    if auth ≠ authority then fail .incorrectAuthority
    requireSigner instr 6
  | _ => fail .invalidAccountData
  -- Verify the new code.
  deployProgram env (buf.data.extract bufferMetadataSize (bufferMetadataSize + elfLen))
    (env.features.active .disable_sbpf_v0_v1_v2_deployment)
  -- Replace the program data: fresh header, new size, new code, zeros after.
  upd (·.setDataFromSlice instr 0 (ByteArray.mk (Array.replicate programdataMetadataSize 0)))
  setDataLength instr 0 programDataLen
  setState instr 0 (.programData slot (some authority))
  let len := (← acctAt instr 0).data.size
  if programdataMetadataSize + elfLen > len then fail .accountDataTooSmall
  requireDataMut instr 0
  requireDistinct instr 0 2
  let buf ← acctAt instr 2
  if bufferMetadataSize > buf.data.size then fail .accountDataTooSmall
  writeData instr 0 programdataMetadataSize
    (buf.data.extract bufferMetadataSize (bufferMetadataSize + elfLen)
      ++ ByteArray.mk (Array.replicate (len - programdataMetadataSize - elfLen) 0))
  -- Fund the program data to rent exemption; the rest goes to the spill
  -- account.
  requireDistinct instr 0 3
  requireDistinct instr 2 3
  checkedAddLamports instr 3 (satAdd (← acctAt instr 0).lamports buf.lamports - required)
  setLamports instr 2 0
  setLamports instr 0 required
  setDataLength instr 2 bufferMetadataSize

def setAuthority (env : Env) : M Unit := do
  requireAccts instr 2
  let present ← keyAt instr 1
  let newAuthority : Option Pubkey ←
    (if instr.accounts.size > 2 then some <$> keyAt instr 2 else pure none)
  match ← stateOf instr 0 with
  | .buffer auth =>
    if newAuthority.isNone then fail .incorrectAuthority
    let some auth := auth | fail .immutable
    if auth ≠ present then fail .incorrectAuthority
    requireSigner instr 1
    setState instr 0 (.buffer newAuthority)
  | .programData slot auth =>
    let some auth := auth | fail .immutable
    if auth ≠ present then fail .incorrectAuthority
    requireSigner instr 1
    -- With `disable_sbpf_v0_v1_v2_deployment`, only sBPF v3+ programs can
    -- be made immutable (the version is the ELF header's `e_flags`).
    let data := (← acctAt instr 0).data
    let flagsOff := programdataMetadataSize + 48
    if newAuthority.isNone && env.features.active .disable_sbpf_v0_v1_v2_deployment
        && data.size ≥ flagsOff + 4 && loadLE data flagsOff 4 < 3 then
      fail .invalidAccountData
    setState instr 0 (.programData slot newAuthority)
  | _ => fail .invalidArgument

def setAuthorityChecked : M Unit := do
  requireAccts instr 3
  let present ← keyAt instr 1
  let newAuthority ← keyAt instr 2
  let check (auth : Option Pubkey) : M Unit := do
    let some auth := auth | fail .immutable
    if auth ≠ present then fail .incorrectAuthority
    requireSigner instr 1
    requireSigner instr 2
  match ← stateOf instr 0 with
  | .buffer auth => check auth; setState instr 0 (.buffer (some newAuthority))
  | .programData slot auth => check auth; setState instr 0 (.programData slot (some newAuthority))
  | _ => fail .invalidArgument

/-- Firedancer `common_close_account`: the authority (account 2) closes
account 0 into account 1. -/
def closeAccount (authority : Option Pubkey) : M Unit := do
  let some authority := authority | fail .immutable
  if authority ≠ (← keyAt instr 2) then fail .incorrectAuthority
  requireSigner instr 2
  checkedAddLamports instr 1 (← acctAt instr 0).lamports
  setLamports instr 0 0
  setDataLength instr 0 sizeOfUninitialized
  setState instr 0 .uninitialized

def close (env : Env) (loader : Pubkey) : M Unit := do
  requireAccts instr 2
  if (instr.accounts[0]?.map (·.indexInTxn)) = (instr.accounts[1]?.map (·.indexInTxn)) then
    fail .invalidArgument
  let closeKey ← keyAt instr 0
  match ← stateOf instr 0 with
  | .uninitialized =>
    checkedAddLamports instr 1 (← acctAt instr 0).lamports
    setLamports instr 0 0
    setDataLength instr 0 sizeOfUninitialized
  | .buffer auth =>
    requireAccts instr 3
    closeAccount instr auth
  | .programData deployedAt auth =>
    requireAccts instr 4
    if !isWritable instr 3 then fail .invalidArgument
    if (← acctAt instr 3).owner ≠ loader then fail .incorrectProgramId
    if (← clockSlot env) = deployedAt then fail .invalidArgument
    match ← stateOf instr 3 with
    | .program pd =>
      if pd ≠ closeKey then fail .invalidArgument
      closeAccount instr auth
    | _ => fail .invalidArgument
  | .program _ => fail .invalidArgument

/-- Firedancer `common_extend_program` without the authority check (the
checked variant is not enabled). -/
def extendProgram (env : Env) (loader : Pubkey) (additional : Nat) : M Unit := do
  if additional = 0 then fail .invalidInstructionData
  let pd ← acctAt instr 0
  let programData ← keyAt instr 0
  if pd.owner ≠ loader then fail .invalidAccountOwner
  if !isWritable instr 0 then fail .invalidArgument
  requireDistinct instr 0 1
  let prog ← acctAt instr 1
  if !isWritable instr 1 then fail .invalidArgument
  if prog.owner ≠ loader then fail .invalidAccountOwner
  match ← stateOf instr 1 with
  | .program p => if p ≠ programData then fail .invalidArgument
  | _ => fail .invalidAccountData
  let oldLen := pd.data.size
  let newLen := satAdd oldLen additional
  if newLen > maxPermittedDataLength then fail .invalidRealloc
  -- SIMD-0431: extensions are at least `minimumExtendProgramBytes`, or exactly up to
  -- the maximum size.
  if additional < minimumExtendProgramBytes && additional ≠ maxPermittedDataLength - oldLen then
    fail .invalidArgument
  let slot ← clockSlot env
  let authority ← match ← stateOf instr 0 with
    | .programData deployedAt auth =>
      if slot = deployedAt then fail .invalidArgument
      if auth.isNone then fail .immutable
      pure auth
    | _ => fail .invalidAccountData
  let rent ← rentOf env
  let payment := max (rentExemptMinimum rent newLen) 1 - pd.lamports
  if payment > 0 then
    let payer ← keyAt instr 3
    invokeSystem instr env (le 2 4 ++ le payment 8)
      #[{ key := payer, isWritable := true, isSigner := true },
        { key := programData, isWritable := true, isSigner := false }] #[]
  setDataLength instr 0 newLen
  let data := (← acctAt instr 0).data
  if programdataMetadataSize > data.size then fail .accountDataTooSmall
  deployProgram env (data.extract programdataMetadataSize newLen) false
  setState instr 0 (.programData slot authority)

/-- Firedancer `process_loader_upgradeable_instruction`. -/
def process (env : Env) : M Unit := do
  let some ix := decode (env.features.active .unbound_loader_v3_instruction_data) instr.data
    | fail .invalidInstructionData
  let some loader := (← get).txn.programKey? instr | fail .unsupportedProgramId
  match ix with
  | .initializeBuffer => initializeBuffer instr
  | .write offset bytes => write instr offset bytes
  | .deployWithMaxDataLen n => deployWithMaxDataLen instr env loader n
  | .upgrade => upgrade instr env loader
  | .setAuthority => setAuthority instr env
  | .setAuthorityChecked => setAuthorityChecked instr
  | .close => close instr env loader
  | .extendProgram n =>
    -- SIMD-0685 disables the instruction; SIMD-0431 constrains extensions
    -- on the earlier path where the instruction is still available.
    if env.features.active .loader_v3_remove_extend_program then fail .invalidInstructionData
    extendProgram instr env loader n
  | .extendProgramChecked _ | .migrate => fail .invalidInstructionData

end

end Svm.LoaderV3
