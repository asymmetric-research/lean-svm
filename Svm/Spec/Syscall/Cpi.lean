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

Only the behaviour with `syscall_parameter_address_restrictions` is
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
/-- `FD_CPI_MAX_ACCOUNT_INFOS`. -/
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

end CpiAbi

/-! ## Memory helpers -/

def pubkeyOf (b : ByteArray) : SysM Pubkey :=
  match Pubkey.ofBytes? b with
  | some k => pure k
  | none => throw .syscall

def readPubkey (l : Loc) : SysM Pubkey := do pubkeyOf (← readBytes l 32)

def loadU64 (l : Loc) : SysM Nat := return ((← getMem).load l 8).toNat

def storeU64 (l : Loc) (v : Nat) : SysM Unit := do
  setMem ((← getMem).store l 8 (BitVec.ofNat 64 v))

/-- Apply a fallible update to the transaction context. -/
def liftTxn (f : TxnCtx → Except InstrError TxnCtx) : SysM Unit := do
  match f (← getCtx).txn with
  | .ok t => modifyCtx fun c => { c with txn := t }
  | .error e => throw (.instr e)

/-! ## The instruction to invoke -/

/-- An account of the instruction to invoke, as the caller names it. -/
structure CpiMeta where
  key : Pubkey
  isWritable : Bool
  isSigner : Bool

structure CpiInstr where
  programId : Pubkey
  metas : Array CpiMeta
  data : ByteArray

/-- Read the instruction at `va`.  C layout: program id pointer, metas
pointer and count, data pointer and length.  Rust layout: metas vector,
data vector (pointer, capacity, length each), program id. -/
def translateInstruction (abi : CpiAbi) (va : Nat) : SysM CpiInstr := do
  let raw ← readBytes (← ld va 8 abi.instrSize) abi.instrSize
  let (metasAddr, metasCnt, dataAddr, dataLen) : Nat × Nat × Nat × Nat :=
    match abi with
    | .c => (u64At raw 8, u64At raw 16, u64At raw 24, u64At raw 32)
    | .rust => (u64At raw 0, u64At raw 16, u64At raw 24, u64At raw 40)
  let programId ← match abi with
    | .c => do readPubkey (← ld (u64At raw 0) 1 32)
    | .rust => pubkeyOf (raw.extract 48 80)
  let metasLoc ← sliceLd metasAddr abi.metaAlign (satMul metasCnt abi.metaSize)
  let dataLoc ← sliceLd dataAddr 1 dataLen
  if metasCnt > maxInstrAccounts then throw .syscall
  if dataLen > maxCpiInstrDataLen then throw .syscall
  charge (satAdd (dataLen / cpiBytesPerUnit)
    (satMul metasCnt accountMetaByteSize / cpiBytesPerUnit))
  let rawMetas ← readSlice metasLoc (metasCnt * abi.metaSize)
  let mut metas : Array CpiMeta := #[]
  for i in [0:metasCnt] do
    let off := i * abi.metaSize
    -- C: key pointer, is_writable, is_signer.  Rust: key, is_signer, is_writable.
    let (isWritable, isSigner) : UInt8 × UInt8 := match abi with
      | .c => (rawMetas.get! (off + 8), rawMetas.get! (off + 9))
      | .rust => (rawMetas.get! (off + 33), rawMetas.get! (off + 32))
    if isSigner > 1 || isWritable > 1 then throw (.instr .invalidArgument)
    let key ← match abi with
      | .c => do readPubkey (← ld (u64At rawMetas off) 1 32)
      | .rust => pubkeyOf (rawMetas.extract off (off + 32))
    metas := metas.push { key, isWritable := isWritable == 1, isSigner := isSigner == 1 }
  return { programId, metas, data := ← readSlice dataLoc dataLen }

/-- Derive the addresses the caller signs for: one per seed list, derived
from the caller's program id.  Unlike `sol_create_program_address`, an
invalid seed list is an error. -/
def translateSigners (seedsVa cnt : Nat) (callerProgram : Pubkey) : SysM (Array ByteArray) := do
  if cnt = 0 then return #[]
  let l ← sliceLd seedsVa 8 (satMul cnt 16)
  if cnt > maxCpiSigners then throw .syscall
  let lists ← readSlice l (cnt * 16)
  let mut signers : Array ByteArray := #[]
  for i in [0:cnt] do
    let seedsCnt := u64At lists (16 * i + 8)
    let sl ← sliceLd (u64At lists (16 * i)) 8 (satMul seedsCnt 16)
    if seedsCnt > pdaSeedsMax then throw (.instr .maxSeedLengthExceeded)
    let vecs ← readSlice sl (seedsCnt * 16)
    let mut seeds : Array ByteArray := #[]
    for j in [0:seedsCnt] do
      let sz := u64At vecs (16 * j + 8)
      seeds := seeds.push (← readSlice (← sliceLd (u64At vecs (16 * j)) 1 sz) sz)
    if seeds.any (·.size > pdaSeedMemMax) then throw .syscall
    match derivePda callerProgram.bytes seeds none with
    | some addr => signers := signers.push addr
    | none => throw .syscall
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

/-- Firedancer `fd_vm_prepare_instruction` (Agave
`prepare_next_instruction`): the callee instruction, with the privileges
of an account being the union over its occurrences. -/
def prepareInstruction (t : TxnCtx) (caller : InstrInfo) (ci : CpiInstr)
    (signers : Array ByteArray) : Except InstrError InstrInfo := do
  let idxs ← ci.metas.mapM fun m =>
    match t.keys.findIdx? (· = m.key) with
    | some i => pure i
    | none => throw .missingAccount
  let flag (sel : CpiMeta → Bool) (idx : Nat) : Bool :=
    (ci.metas.zip idxs).any fun (m, i) => i == idx && sel m
  let some programIdx := t.keys.findIdx? (· = ci.programId) | throw .missingAccount
  let callerIdx (idx : Nat) : Option Nat := caller.accounts.findIdx? (·.indexInTxn == idx)
  let mut seen : Array Nat := #[]
  for idx in idxs do
    if seen.contains idx then continue
    seen := seen.push idx
    let some ci := callerIdx idx | throw .missingAccount
    if flag (·.isWritable) idx && !TxnCtx.isWritableIdx caller ci then throw .privilegeEscalation
    if flag (·.isSigner) idx && !(TxnCtx.isSignerIdx caller ci
        || signers.contains ((t.keys[idx]?.map (·.bytes)).getD ByteArray.empty)) then
      throw .privilegeEscalation
  if (callerIdx programIdx).isNone then throw .missingAccount
  let accounts := idxs.map fun idx =>
    { indexInTxn := idx, indexInCaller := (callerIdx idx).getD 0
      isWritable := flag (·.isWritable) idx, isSigner := flag (·.isSigner) idx : InstrAccount }
  return { programIdx, accounts, data := ci.data }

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
  let ownerAddr := match abi with
    | .c => u64At rawInfos (base + 32)
    | .rust => u64At rawInfos (base + 24)
  if u64At rawInfos base ≠ m.vmKeyAddr then throw .syscall
  if ownerAddr ≠ m.vmOwnerAddr then throw .syscall
  let lamportsVaddr ← match abi with
    | .c => pure (u64At rawInfos (base + 8))
    | .rust => do
      let cell := refCellPayload (u64At rawInfos (base + 8))
      let v ← loadU64 (← ld cell 8 8)
      -- The cell itself must not live in the input region.
      if cell ≥ inputStart then throw .syscall
      pure v
  if lamportsVaddr ≠ m.vmLamportsAddr then throw .syscall
  let lamports ← st lamportsVaddr 8 8
  let owner ← st ownerAddr 1 32
  let (dataVaddr, lenVaddr) ← match abi with
    | .c => pure (u64At rawInfos (base + 24), infosVa + base + 16)
    | .rust => do
      let cell := refCellPayload (u64At rawInfos (base + 16))
      if cell ≥ inputStart then throw .syscall
      let slice ← readBytes (← ld cell 8 16) 16
      pure (u64At slice 0, satAdd cell 8)
  if dataVaddr ≠ m.vmDataAddr then throw .syscall
  if lenVaddr ≥ inputStart then throw .syscall
  let len ← st lenVaddr 1 8
  let claimed ← loadU64 len
  let reserved := reservedFor ctx.isDeprecated m.originalDataLen
  if claimed > reserved then throw (.instr .invalidRealloc)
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
  for i in [0:callee.accounts.size] do
    let a := callee.accounts[i]!
    if callee.accounts.findIdx? (·.indexInTxn == a.indexInTxn) ≠ some i then continue
    let t := (← getCtx).txn
    let some acct := t.accounts[a.indexInTxn]? | throw (.instr .missingAccount)
    if acct.executable then
      -- Executable accounts cannot change; only their size is billed.
      charge (acct.data.size / cpiBytesPerUnit)
      continue
    let key := (t.keys[a.indexInTxn]?.map (·.bytes)).getD ByteArray.empty
    let some j := infoKeys.findIdx? (· = key) | throw (.instr .missingAccount)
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
  let some (_, acct) := ctx.txn.instrAcct? caller i | throw (.instr .missingAccount)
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
      if acct.data ≠ bytes then throw (.instr e)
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
    | throw (.instr .missingAccount)
  let vas := ctx.features.active .virtual_address_space_adjustments
  let direct := vas && ctx.features.active .account_data_direct_mapping
  storeU64 ca.lamports acct.lamports
  writeBytes ca.owner acct.owner.bytes
  let prev ← loadU64 ca.len
  let post := acct.data.size
  if post > reservedFor ctx.isDeprecated ca.origDataLen then throw (.instr .invalidRealloc)
  let mut data := ca.data
  let mut serializedLen := ca.serializedLen
  if prev ≠ post then
    if !direct then
      if post < prev then
        if serializedLen < post then throw (.instr .accountDataTooSmall)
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
    if serializedLen ≠ post then throw (.instr .accountDataTooSmall)
    writeSerialized data acct.data

/-- Firedancer `fd_vm_cpi_update_caller_account_region`: with
`virtual_address_space_adjustments`, the caller's data region for the
account takes the account's new length and writability. -/
def updateCallerRegion (ca : CallerAccount) : SysM Unit := do
  let ctx ← getCtx
  if reservedFor ctx.isDeprecated ca.origDataLen = 0 then return
  let some ri := ctx.accMetas[ca.indexInCaller]?.bind (·.regionIdx) | return
  let some (_, acct) := ctx.txn.instrAcct? ctx.instr ca.indexInCaller
    | throw (.instr .missingAccount)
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
  let some callerProgram := ctx.txn.programKey? ctx.instr | throw (.instr .unsupportedProgramId)
  let signers ← translateSigners seedsVa seedsCnt callerProgram
  if !authorizedProgram ci.programId ci.data then throw .syscall
  let callee ← match prepareInstruction ctx.txn ctx.instr ci signers with
    | .ok callee => pure callee
    | .error e => throw (.instr e)
  -- Account infos must lie outside the input region, where the caller's
  -- copies of the accounts are.
  let infosSz := satMul infoCnt abi.infoSize
  if satAdd infosVa infosSz ≥ inputRegionStart.toNat then throw .syscall
  let infosLoc ← sliceLd infosVa 8 infosSz
  if infoCnt > maxCpiAccountInfos then throw .syscall
  charge (satMul infoCnt accountInfoByteSize / cpiBytesPerUnit)
  let rawInfos ← readSlice infosLoc infosSz
  let mut infoKeys : Array ByteArray := #[]
  for j in [0:infoCnt] do
    infoKeys := infoKeys.push
      (← readBytes (← ld (u64At rawInfos (j * abi.infoSize)) 1 32) 32)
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
               ctx := { s.ctx with txn := o.txn, unmodelled := o.unmodelled <|> s.ctx.unmodelled } }
  if o.unmodelled.isSome then throw .syscall
  if let .error e := o.result then throw (.instr e)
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
    catch e => sync true; throw e
    sync true

end Svm.Sys
