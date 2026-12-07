import Svm.Spec.Syscall.Pda
import Svm.Spec.Runtime.AccountRegions

/-!
# Cross-program invocation

Models: Firedancer `fd_vm_syscall_cpi_{c,rust}`
(`src/flamenco/vm/syscall/fd_vm_syscall_cpi.c`, `fd_vm_syscall_cpi_common.c`)
and `fd_vm_prepare_instruction`.
Agave: `program-runtime/src/cpi.rs` (`cpi_common`),
`InvokeContext::prepare_next_instruction`.

`sol_invoke_signed_{c,rust}` lets a program run an instruction of another
program on a subset of its own accounts.  The two syscalls differ only in
the memory layout of their arguments (`CpiAbi`).  The steps:

1. read the instruction (program, account metas, data) from the caller's
   memory;
2. derive the program addresses the caller signs for from its seeds;
3. build the callee instruction, checking that it does not ask for more
   than the caller has: every account and the program must be accounts of
   the caller's instruction, a writable account must be writable in the
   caller, a signer must be a signer in the caller or one of the derived
   addresses (`prepareInstruction`);
4. locate, for each account passed, the caller's `AccountInfo` and through
   it the caller's copy of the account in its input region
   (`translateAccounts`);
5. copy what the caller changed in those copies to the accounts, subject
   to the account modification rules (`updateCalleeAccount`);
6. execute the callee instruction;
7. copy what the callee changed back into the caller's memory
   (`updateCallerAccount`, `updateCallerRegion`).

Only the SIMD-0459 behaviour with `syscall_parameter_address_restrictions` is
defined (see `Svm.Spec.Mainnet`): the pointers in an `AccountInfo` must be
the ones the loader serialized.

A failed invocation fails the calling instruction, so nothing the caller
could do afterwards is observable.
-/

namespace Svm.Sys

/-- `FD_VM_INVOKE_UNITS`. -/
def invokeUnits : Nat := 946
/-- `FD_RUNTIME_CPI_MAX_INSTR_DATA_LEN`. -/
def maxCpiInstrDataLen : Nat := 10 * 1024
/-- SIMD-0339: 255 account infos inclusive. Their CU cost uses the fixed
`accountInfoByteSize`, not the serialized size of the caller's C or Rust layout. -/
def maxCpiAccountInfos : Nat := 255
/-- `FD_CPI_MAX_SIGNER_CNT`. -/
def maxCpiSigners : Nat := 16
/-- `FD_VM_ACCOUNT_INFO_BYTE_SIZE`: the size an account info is billed at,
whatever the ABI. -/
def accountInfoByteSize : Nat := 80
/-- `FD_VM_RUST_ACCOUNT_META_SIZE`: likewise for an account meta. -/
def accountMetaByteSize : Nat := 34

/-- The two argument layouts of the invoke syscalls. -/
inductive CpiAbi where
  | c
  | rust
  deriving DecidableEq

namespace CpiAbi

/-- `SolInstruction` / Rust `Instruction` (`StableInstruction`). -/
def instrSize : CpiAbi → Nat
  | .c => 40
  | .rust => 80

def metaSize : CpiAbi → Nat
  | .c => 16
  | .rust => 34

def metaAlign : CpiAbi → Nat
  | .c => 8
  | .rust => 1

/-- `SolAccountInfo` / Rust `AccountInfo`. -/
def infoSize : CpiAbi → Nat
  | .c => 56
  | .rust => 48

/-- Offset of `data_len` inside C `SolAccountInfo`. -/
def cDataLenOff : Nat := 16

/-- Decoded CPI instruction header; C gives the program id by pointer, Rust inline. -/
structure RawInstr where
  program : Sum Nat Pubkey := .inl 0
  metas : SliceDesc := {}
  data : SliceDesc := {}
  deriving Inhabited

/-- Decoded CPI account meta; C gives the pubkey by pointer, Rust inline. -/
structure RawMeta where
  key : Sum Nat Pubkey := .inl 0
  isWritable : UInt8 := 0
  isSigner : UInt8 := 0
  deriving Inhabited

/-- C `SolAccountInfo` (56 bytes). -/
structure CAccountInfo where
  keyAddr : Nat := 0
  lamportsAddr : Nat := 0
  dataAddr : Nat := 0
  ownerAddr : Nat := 0
  deriving Inhabited

/-- Rust `AccountInfo` (48 bytes): `Rc<RefCell<...>>` pointers for lamports and data. -/
structure RustAccountInfo where
  keyAddr : Nat := 0
  lamportsRc : Nat := 0
  dataRc : Nat := 0
  ownerAddr : Nat := 0
  deriving Inhabited

section
open Bincode Codec

/-- Rust `StableVec` `(addr, cap, len)`, discarding `cap`. -/
private def stableVec : Codec SliceDesc := record do
  let vaddr ← field (·.vaddr) u64
  field (fun _ => ()) (skip 8)
  let len ← field (·.len) u64
  return { vaddr, len }

def instrCodec : CpiAbi → Codec RawInstr
  | .c => record do
    let p ← field (fun | { program := .inl a, .. } => a | _ => 0) u64
    let metas ← field (·.metas) SliceDesc.codec
    let data ← field (·.data) SliceDesc.codec
    return { program := .inl p, metas, data }
  | .rust => record do
    let metas ← field (·.metas) stableVec
    let data ← field (·.data) stableVec
    let p ← field (fun | { program := .inr k, .. } => k | _ => .zero) key
    return { program := .inr p, metas, data }

def metaCodec : CpiAbi → Codec RawMeta
  | .c => record do
    let k ← field (fun | { key := .inl a, .. } => a | _ => 0) u64
    let isWritable ← field (·.isWritable) byte
    let isSigner ← field (·.isSigner) byte
    field (fun _ => ()) (skip 6)
    return { key := .inl k, isWritable, isSigner }
  | .rust => record do
    let k ← field (fun | { key := .inr pk, .. } => pk | _ => .zero) key
    let isSigner ← field (·.isSigner) byte
    let isWritable ← field (·.isWritable) byte
    return { key := .inr k, isWritable, isSigner }

def cInfoCodec : Codec CAccountInfo := record do
  let keyAddr ← field (·.keyAddr) u64
  let lamportsAddr ← field (·.lamportsAddr) u64
  field (fun _ => ()) (skip 8)  -- `data_len`
  let dataAddr ← field (·.dataAddr) u64
  let ownerAddr ← field (·.ownerAddr) u64
  field (fun _ => ()) (skip 16) -- `rent_epoch`, flags and padding
  return { keyAddr, lamportsAddr, dataAddr, ownerAddr }

def rustInfoCodec : Codec RustAccountInfo := record do
  let keyAddr ← field (·.keyAddr) u64
  let lamportsRc ← field (·.lamportsRc) u64
  let dataRc ← field (·.dataRc) u64
  let ownerAddr ← field (·.ownerAddr) u64
  field (fun _ => ()) (skip 16) -- `rent_epoch`, flags and padding
  return { keyAddr, lamportsRc, dataRc, ownerAddr }

end

end CpiAbi

/-! ## Memory helpers -/

def pubkeyOf (b : ByteArray) : SysM Pubkey :=
  match Pubkey.ofBytes? b with
  | some k => pure k
  | none => fail .syscall

def readPubkey (l : Loc) : SysM Pubkey := do pubkeyOf (← readBytes l 32)

def loadU64 (l : Loc) : SysM Nat := return ((← getMem).load l 8).toNat

def storeU64 (l : Loc) (v : Nat) : SysM Unit := do
  setMem ((← getMem).store l 8 (UInt64.ofNat v))

/-- Apply a fallible update to the transaction context. -/
def liftTxn (f : TxnCtx → Except InstrError TxnCtx) : SysM Unit := do
  match f (← getCtx).txn with
  | .ok t => modifyCtx fun c => { c with txn := t }
  | .error e => fail (.instr e)

/-! ## The instruction to invoke -/

/-- Read the instruction at `va`.  C layout: program id pointer, metas
pointer and count, data pointer and length.  Rust layout: metas vector,
data vector (pointer, capacity, length each), program id. -/
def translateInstruction (abi : CpiAbi) (va : Nat) : SysM CpiInstr := do
  let raw ← readBytes (← ld va 8 abi.instrSize) abi.instrSize
  let hdr := abi.instrCodec.readAt abi.instrSize raw 0
  let programId ← match hdr.program with
    | .inl addr => do readPubkey (← ld addr 1 32)
    | .inr k => pure k
  let metasCnt := hdr.metas.len
  let dataLen := hdr.data.len
  let metasLoc ← sliceLd hdr.metas.vaddr abi.metaAlign (satMul metasCnt abi.metaSize)
  let dataLoc ← sliceLd hdr.data.vaddr 1 dataLen
  if metasCnt > maxInstrAccounts then fail .syscall
  if dataLen > maxCpiInstrDataLen then fail .syscall
  charge (satAdd (dataLen / cpiBytesPerUnit)
    (satMul metasCnt accountMetaByteSize / cpiBytesPerUnit))
  let rawMetas ← readSlice metasLoc (metasCnt * abi.metaSize)
  let mut metas : Array CpiMeta := #[]
  for i in [0:metasCnt] do
    let m := abi.metaCodec.readAt abi.metaSize rawMetas (i * abi.metaSize)
    if m.isSigner > 1 || m.isWritable > 1 then fail (.instr .invalidArgument)
    let key ← match m.key with
      | .inl addr => do readPubkey (← ld addr 1 32)
      | .inr k => pure k
    metas := metas.push { key, isWritable := m.isWritable == 1, isSigner := m.isSigner == 1 }
  return { programId, metas, data := ← readSlice dataLoc dataLen }

/-- Derive the addresses the caller signs for: one per seed list, derived
from the caller's program id.  Unlike `sol_create_program_address`, an
invalid seed list is an error. -/
def translateSigners (seedsVa cnt : Nat) (callerProgram : Pubkey) : SysM (Array ByteArray) := do
  if cnt = 0 then return #[]
  let lists ← readSliceDescs seedsVa cnt (some (maxCpiSigners, .syscall))
  let mut signers : Array ByteArray := #[]
  for list in lists do
    let seedDescs ← readSliceDescs list.vaddr list.len (some (pdaSeedsMax, .instr .maxSeedLengthExceeded))
    let mut seeds : Array ByteArray := #[]
    for d in seedDescs do
      seeds := seeds.push (← readDescBytes d)
    if seeds.any (·.size > pdaSeedMemMax) then fail .syscall
    match derivePda callerProgram.bytes seeds none with
    | some addr => signers := signers.push addr
    | none => fail .syscall
  return signers

/-- Firedancer `fd_vm_syscall_cpi_check_authorized_program`: loaders and
precompiles cannot be invoked, except the upgradeable loader for upgrade
(3), set authority (4), close (5) and set authority checked (7). -/
def authorizedProgram (programId : Pubkey) (data : ByteArray) : Bool :=
  let tag : Option Nat := if data.size = 0 then none else some (data.get! 0).toNat
  !(programId = Pubkey.nativeLoader || programId = Pubkey.bpfLoader
    || programId = Pubkey.bpfLoaderDeprecated
    || (programId = Pubkey.bpfLoaderUpgradeable && !([some 3, some 4, some 5, some 7].contains tag))
    || precompiles.contains programId)

/-! ## The caller's view of an account -/

/-- Where the caller keeps its copy of an account passed to the callee
(Firedancer `fd_vm_cpi_caller_account_t`, Agave `CallerAccount`). -/
structure CallerAccount where
  /-- Index among the caller's instruction accounts. -/
  indexInCaller : Nat
  lamports : Loc
  owner : Loc
  /-- The data length field of the caller's `AccountInfo`. -/
  len : Loc
  vmDataAddr : Nat
  /-- Start of the serialized account data; `none` if it is empty or the
  data is mapped directly. -/
  data : Option Loc
  /-- Length of the serialized data (0 if mapped directly). -/
  serializedLen : Nat
  origDataLen : Nat
  /-- The callee may write the account, so its state is copied back. -/
  writable : Bool

/-- Address space reserved for an account's data in the caller's input
region. -/
def reservedFor (isDeprecated : Bool) (origDataLen : Nat) : Nat :=
  if isDeprecated then origDataLen else origDataLen + maxPermittedDataIncrease

/-- Address of the value inside a Rust `Rc<RefCell<T>>`: past the two
reference counts and the borrow flag. -/
def refCellPayload (rc : Nat) : Nat := (rc + 24) % 2 ^ 64

/-- `n` bytes of an account's serialized data.  With
`virtual_address_space_adjustments` the data is the account's own region,
whose backing buffer extends past the region's current end with zeros. -/
def readSerialized (l : Option Loc) (n : Nat) : SysM ByteArray := do
  match l with
  | none => return zeros n
  | some l =>
    let b := ((← getMem).bytes l.region).extract l.off (l.off + n)
    return b ++ zeros (n - b.size)

def writeSerialized (l : Option Loc) (b : ByteArray) : SysM Unit :=
  match l with
  | some l => writeBytes l b
  | none => pure ()

/-- Zero bytes `[a, b)` of an account's serialized data, as far as they are
backed by memory. -/
def zeroSerialized (l : Option Loc) (a b : Nat) : SysM Unit := do
  let some l := l | return
  let stop := min (l.off + b) ((← getMem).bytes l.region).size
  if l.off + a < stop then writeBytes ⟨l.region, l.off + a⟩ (zeros (stop - (l.off + a)))

/-- Firedancer `from_account_info` part of
`fd_vm_syscall_cpi_translate_and_update_accounts`: check that account info
`j` points at the serialized copy of caller account `callerIdx` and locate
its fields.  C layout: key, lamports, data length, data, owner pointers.
Rust layout: key pointer, `Rc<RefCell<&mut u64>>` lamports,
`Rc<RefCell<&mut [u8]>>` data, owner pointer. -/
def translateCallerAccount (abi : CpiAbi) (infosVa : Nat) (rawInfos : ByteArray) (j callerIdx : Nat)
    (writable : Bool) : SysM CallerAccount := do
  let ctx ← getCtx
  let m := ctx.accMetas[callerIdx]?.getD {}
  let inputStart := inputRegionStart.toNat
  let base := j * abi.infoSize
  let cInfo := CpiAbi.cInfoCodec.readAt abi.infoSize rawInfos base
  let rInfo := CpiAbi.rustInfoCodec.readAt abi.infoSize rawInfos base
  let (keyAddr, ownerAddr) := match abi with
    | .c => (cInfo.keyAddr, cInfo.ownerAddr)
    | .rust => (rInfo.keyAddr, rInfo.ownerAddr)
  if keyAddr ≠ m.vmKeyAddr then fail .syscall
  if ownerAddr ≠ m.vmOwnerAddr then fail .syscall
  let lamportsVaddr ← match abi with
    | .c => pure cInfo.lamportsAddr
    | .rust => do
      let cell := refCellPayload rInfo.lamportsRc
      let v ← loadU64 (← ld cell 8 8)
      -- The cell itself must not live in the input region.
      if cell ≥ inputStart then fail .syscall
      pure v
  if lamportsVaddr ≠ m.vmLamportsAddr then fail .syscall
  let lamports ← st lamportsVaddr 8 8
  let owner ← st ownerAddr 1 32
  let (dataVaddr, lenVaddr) ← match abi with
    | .c => pure (cInfo.dataAddr, infosVa + base + CpiAbi.cDataLenOff)
    | .rust => do
      let cell := refCellPayload rInfo.dataRc
      if cell ≥ inputStart then fail .syscall
      let slice ← readBytes (← ld cell 8 SliceDesc.size) SliceDesc.size
      let desc := SliceDesc.codec.readAt SliceDesc.size slice 0
      pure (desc.vaddr, satAdd cell 8)
  if dataVaddr ≠ m.vmDataAddr then fail .syscall
  if lenVaddr ≥ inputStart then fail .syscall
  let len ← st lenVaddr 1 8
  let claimed ← loadU64 len
  let reserved := reservedFor ctx.isDeprecated m.originalDataLen
  if claimed > reserved then fail (.instr .invalidRealloc)
  let vas := ctx.features.active .virtual_address_space_adjustments
  let (data, serializedLen) ←
    if vas && ctx.features.active .account_data_direct_mapping then pure (none, 0)
    else if vas then do
      -- The serialized data is the account's data region, located from the
      -- start of the input region rather than by translating its address.
      let _ ← sliceSt inputStart 1 1
      let region := if reserved = 0 then none else m.regionIdx.map fun ri => (⟨.input (ri + 1), 0⟩ : Loc)
      pure (region, claimed)
    else do pure (← sliceSt dataVaddr 1 claimed, claimed)
  charge (claimed / cpiBytesPerUnit)
  return { indexInCaller := callerIdx, lamports, owner, len, vmDataAddr := dataVaddr, data
           serializedLen, origDataLen := m.originalDataLen, writable }

/-- Firedancer `fd_vm_syscall_cpi_translate_and_update_accounts`: the
caller's view of every distinct, non-executable account of the callee
instruction.  `infoKeys` are the keys of the caller's account infos. -/
def translateAccounts (abi : CpiAbi) (infosVa : Nat) (rawInfos : ByteArray)
    (infoKeys : Array ByteArray) (callee : InstrInfo) : SysM (Array CallerAccount) := do
  let mut out : Array CallerAccount := #[]
  for h : i in [0:callee.accounts.size] do
    let a := callee.accounts[i]
    if callee.accounts.findIdx? (·.indexInTxn == a.indexInTxn) ≠ some i then continue
    let t := (← getCtx).txn
    let some acct := t.accounts[a.indexInTxn]? | fail (.instr .missingAccount)
    if acct.executable then
      -- SIMD-0162 retains this specific use of the executable bit: ignore
      -- caller-side changes during CPI synchronization, but bill the data.
      charge (acct.data.size / cpiBytesPerUnit)
      continue
    let key := (t.keys[a.indexInTxn]?.map (·.bytes)).getD ByteArray.empty
    let some j := infoKeys.findIdx? (· = key) | fail (.instr .missingAccount)
    out := out.push (← translateCallerAccount abi infosVa rawInfos j a.indexInCaller a.isWritable)
  return out

/-! ## Synchronising accounts with the caller's copies -/

/-- Firedancer `fd_vm_syscall_cpi_update_callee_acc` (Agave
`update_callee_account`): apply what the caller changed in its copy of an
account, as the caller's instruction is allowed to.  Returns whether the
caller's memory region for the account must be refreshed afterwards. -/
def updateCalleeAccount (ca : CallerAccount) : SysM Bool := do
  let ctx ← getCtx
  let caller := ctx.instr
  let i := ca.indexInCaller
  let vas := ctx.features.active .virtual_address_space_adjustments
  let direct := ctx.features.active .account_data_direct_mapping
  let some (_, acct) := ctx.txn.instrAcct? caller i | fail (.instr .missingAccount)
  let mut refresh := false
  let lamports ← loadU64 ca.lamports
  if acct.lamports ≠ lamports then liftTxn (·.setLamports caller i lamports)
  if vas then
    let prev := acct.data.size
    let post ← loadU64 ca.len
    if prev ≠ post then
      -- A shrunk account leaves no stale bytes behind.
      if !direct && post < prev then zeroSerialized ca.data post prev
      liftTxn (·.setDataLength caller i post)
      refresh := true
    if !direct && ((← getCtx).txn.canDataBeChanged caller i).isOk then
      let bytes ← readSerialized ca.data ca.serializedLen
      liftTxn (·.setDataFromSlice caller i bytes)
  else
    let bytes ← readSerialized ca.data ca.serializedLen
    match (← getCtx).txn.canDataBeResized caller i ca.serializedLen with
    | .ok () => liftTxn (·.setDataFromSlice caller i bytes)
    | .error e =>
      -- The caller cannot change the data: it must not have.
      if acct.data ≠ bytes then fail (.instr e)
  let owner ← readPubkey ca.owner
  if acct.owner ≠ owner then
    liftTxn (·.setOwner caller i owner)
    refresh := true
  return refresh

/-- Firedancer `fd_vm_cpi_update_caller_acc` (Agave
`update_caller_account`): copy the account's state after the callee ran
into the caller's copy. -/
def updateCallerAccount (ca : CallerAccount) : SysM Unit := do
  let ctx ← getCtx
  let some (_, acct) := ctx.txn.instrAcct? ctx.instr ca.indexInCaller
    | fail (.instr .missingAccount)
  let vas := ctx.features.active .virtual_address_space_adjustments
  let direct := vas && ctx.features.active .account_data_direct_mapping
  storeU64 ca.lamports acct.lamports
  writeBytes ca.owner acct.owner.bytes
  let prev ← loadU64 ca.len
  let post := acct.data.size
  if post > reservedFor ctx.isDeprecated ca.origDataLen then fail (.instr .invalidRealloc)
  let mut data := ca.data
  let mut serializedLen := ca.serializedLen
  if prev ≠ post then
    if !direct then
      if post < prev then
        if serializedLen < post then fail (.instr .accountDataTooSmall)
        zeroSerialized data post serializedLen
      if vas then
        let _ ← sliceSt inputRegionStart.toNat 1 1
      else
        data ← sliceSt ca.vmDataAddr 1 post
      serializedLen := post
    storeU64 ca.len post
    -- The length the loader serialized just before the data.
    storeU64 (← st (ca.vmDataAddr - 8) 8 8) post
  if !direct then
    if serializedLen ≠ post then fail (.instr .accountDataTooSmall)
    writeSerialized data acct.data

/-- Firedancer `fd_vm_cpi_update_caller_account_region`: with
`virtual_address_space_adjustments`, the caller's data region for the
account takes the account's new length and writability. -/
def updateCallerRegion (ca : CallerAccount) : SysM Unit := do
  let ctx ← getCtx
  if reservedFor ctx.isDeprecated ca.origDataLen = 0 then return
  let some ri := ctx.accMetas[ca.indexInCaller]?.bind (·.regionIdx) | return
  let some (_, acct) := ctx.txn.instrAcct? ctx.instr ca.indexInCaller
    | fail (.instr .missingAccount)
  let writable := (ctx.txn.canDataBeChanged ctx.instr ca.indexInCaller).isOk
  let direct := ctx.features.active .account_data_direct_mapping
  let n := acct.data.size
  let m ← getMem
  setMem { m with input := m.input.modify (ri + 1) fun r =>
    { r with writable
             data := if direct then acct.data else r.data.extract 0 n ++ zeros (n - r.data.size) } }

/-! ## The syscall -/

/-- `sol_invoke_signed_{c,rust}` proper; `invokeSigned` adds the
synchronisation of accounts and memory around it. -/
def invokeSignedCore (abi : CpiAbi) (invoke : Invoker)
    (instrVa infosVa infoCnt seedsVa seedsCnt : Nat) : SysM Unit := do
  charge invokeUnits
  let ci ← translateInstruction abi instrVa
  let ctx ← getCtx
  let some callerProgram := ctx.txn.programKey? ctx.instr | fail (.instr .unsupportedProgramId)
  let signers ← translateSigners seedsVa seedsCnt callerProgram
  if !authorizedProgram ci.programId ci.data then fail .syscall
  let callee ← match prepareInstruction ctx.txn ctx.instr ci signers with
    | .ok callee => pure callee
    | .error e => fail (.instr e)
  -- Account infos must lie outside the input region, where the caller's
  -- copies of the accounts are.
  let infosSz := satMul infoCnt abi.infoSize
  if satAdd infosVa infosSz ≥ inputRegionStart.toNat then fail .syscall
  let infosLoc ← sliceLd infosVa 8 infosSz
  if infoCnt > maxCpiAccountInfos then fail .syscall
  charge (satMul infoCnt accountInfoByteSize / cpiBytesPerUnit)
  let rawInfos ← readSlice infosLoc infosSz
  let mut infoKeys : Array ByteArray := #[]
  for j in [0:infoCnt] do
    let keyAddr := Bincode.Codec.u64.readAt 8 rawInfos (j * abi.infoSize)
    infoKeys := infoKeys.push (← readBytes (← ld keyAddr 1 32) 32)
  let accounts ← translateAccounts abi infosVa rawInfos infoKeys callee
  let mut refresh : Array Bool := #[]
  for ca in accounts do
    refresh := refresh.push (ca.writable || (← updateCalleeAccount ca))
  -- Execute the callee on the caller's remaining compute units.
  let s ← get
  let t := { s.ctx.txn with
    trace := s.ctx.txn.trace.push { instr := callee, stackHeight := s.ctx.txn.stackHeight + 1 } }
  let o := invoke t callee s.vm.cu
  set { s with vm := { s.vm with cu := o.cu }
               ctx := { s.ctx with txn := o.txn } }
  match o.result with
  | .error h => throw (h.map .instr)
  | .ok () => pure ()
  setR0 0
  for ca in accounts do
    if ca.writable then updateCallerAccount ca
  if (← getCtx).features.active .virtual_address_space_adjustments then
    for (ca, r) in accounts.zip refresh do
      if r then updateCallerRegion ca

/-- `sol_invoke_signed_c` / `sol_invoke_signed_rust`.

The account table is brought up to date with the caller's memory before
anything reads it, and the memory with the account table when the syscall
is done (`pullAccounts`, `pushAccounts`). -/
def invokeSigned (abi : CpiAbi) (invoke : Invoker) : Syscall :=
  fun instrVa infosVa infoCnt seedsVa seedsCnt => do
    let sync (toMemory : Bool) : SysM Unit := modify fun s =>
      if toMemory then
        { s with vm := { s.vm with
            toMachine := s.vm.toMachine.setMem
              (pushAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem) } }
      else
        { s with ctx := { s.ctx with
            txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } }
    sync false
    try invokeSignedCore abi invoke instrVa infosVa infoCnt seedsVa seedsCnt
    catch
      | .gap g => throw (.gap g)
      | .failed e => sync true; fail e
    sync true

end Svm.Sys
