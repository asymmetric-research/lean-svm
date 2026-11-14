import Svm.Spec.Syscall.Table
import Svm.Spec.Loader.Elf
import Svm.Spec.Sbpf.Verify
import Svm.Spec.Runtime.AccountRegions
import Svm.Spec.Runtime.Deserialize
import Svm.Spec.Runtime.LoaderState
import Svm.Spec.Program.System

/-!
# Instruction execution

Executes one instruction: push it on the instruction stack, run the
program it names, pop it and check that lamports are conserved.

Models: Firedancer `fd_execute_instr`, `fd_executor_lookup_native_program`
(`src/flamenco/runtime/fd_executor.c`) and the BPF loader's execute path
`fd_bpf_loader_program_execute` / `bpf_execute`
(`src/flamenco/runtime/program/fd_bpf_loader_program.c`).
Agave: `program-runtime/src/invoke_context.rs`, `programs/bpf_loader`.

A program can invoke another program, which makes instruction execution
recursive.  The instruction stack holds at most
`maxInstructionStackDepth` instructions, so the recursion is defined by
structural recursion on the number of stack slots still free
(`executeInstrN`); `executeInstr` supplies that number.

The model is partial: some builtin programs, loader management
instructions, precompiles and syscalls are not defined yet.  Reaching one
is reported in `InstrOutcome.unmodelled`, never silently approximated.
-/

namespace Svm

/-- Execution environment of a transaction: what it can read but does not
own. -/
structure ExecEnv where
  features : FeatureSet
  sysvars : SysvarCache
  slot : Nat
  /-- Program-data accounts the transaction loaded for execution
  (Firedancer `txn_out->accounts.executable`). -/
  executables : Array (Pubkey × Account) := #[]
  /-- Requested heap size (compute budget). -/
  heapSize : Nat := 32 * 1024
  /-- Newest entry of the blockhash queue: hash and lamports per signature. -/
  lastBlockhash : ByteArray × Nat := (ByteArray.mk (Array.replicate 32 0), 0)

/-- `FD_VM_HEAP_MAX`. -/
def heapMax : Nat := 256 * 1024

/-- Firedancer `calculate_heap_cost`: 8 units per 32 KiB page beyond the
first. -/
def heapCost (heapSize : Nat) : Nat := ((heapSize + 32 * 1024 - 1) / (32 * 1024) - 1) * 8

/-- Firedancer `program_error_to_instr_error`: a nonzero return value of a
program. -/
def programError (status : Nat) : InstrError :=
  match status / 2 ^ 32, status % 2 ^ 32 with
  | 1, 0 => .custom 0
  | 2, 0 => .invalidArgument
  | 3, 0 => .invalidInstructionData
  | 4, 0 => .invalidAccountData
  | 5, 0 => .accountDataTooSmall
  | 6, 0 => .insufficientFunds
  | 7, 0 => .incorrectProgramId
  | 8, 0 => .missingRequiredSignature
  | 9, 0 => .accountAlreadyInitialized
  | 10, 0 => .uninitializedAccount
  | 11, 0 => .notEnoughAccountKeys
  | 12, 0 => .accountBorrowFailed
  | 13, 0 => .maxSeedLengthExceeded
  | 14, 0 => .invalidSeeds
  | 15, 0 => .borshIoError
  | 16, 0 => .accountNotRentExempt
  | 17, 0 => .unsupportedSysvar
  | 18, 0 => .illegalOwner
  | 19, 0 => .maxAccountsDataAllocationsExceeded
  | 20, 0 => .invalidRealloc
  | 21, 0 => .maxInstructionTraceLengthExceeded
  | 22, 0 => .builtinProgramsMustConsumeComputeUnits
  | 23, 0 => .invalidAccountOwner
  | 24, 0 => .arithmeticOverflow
  | 25, 0 => .immutable
  | 26, 0 => .incorrectAuthority
  | 0, code => .custom (BitVec.ofNat 32 code)
  | _, _ => .invalidError

/-! ## Loading a program for execution -/

/-- The VM program for a loaded ELF under the given features (Firedancer:
program cache record and `fd_vm_init`). -/
def Elf.Loaded.toProgram (l : Elf.Loaded) (f : FeatureSet) : Program :=
  let keys := (registeredSyscalls f false).map symbolKey
  let dests : Array Bool := l.calldests.foldl (init := Array.replicate l.textCnt false)
    fun a pc => if pc < l.textCnt then a.set! pc true else a
  { version := l.version, text := l.textWords, entryPc := l.entryPc
    textOff := if l.version.lowerRodataVaddr then 0 else l.textOff
    isCalldest := fun pc => dests.getD pc false
    isSyscall := fun k => keys.contains (UInt32.ofNat k.toNat)
    vasAdjust := f.active .virtual_address_space_adjustments }

/-- Firedancer `fd_prog_info` and the program cache load: locate the ELF in
the account holding it, load it without deployment checks and verify it.
`none` means "Program is not deployed". -/
def loadProgram (f : FeatureSet) (acct : Account) : Option Elf.Loaded := do
  let elf ←
    if acct.owner = Pubkey.bpfLoaderUpgradeable then do
      if acct.data.size < programdataMetadataSize then none
      let .programData .. ← LoaderState.decode acct.data | none
      some (acct.data.extract programdataMetadataSize acct.data.size)
    else if acct.owner = Pubkey.bpfLoader || acct.owner = Pubkey.bpfLoaderDeprecated then
      some acct.data
    else none
  let l ← (Elf.load (Elf.configFor f false) elf).toOption
  match verify (l.toProgram f) with
  | .ok () => some l
  | .error _ => none

/-- Firedancer `fd_runtime_get_executable_account`: an account of the
transaction (if funded), else a loaded program-data account. -/
def ExecEnv.executableAccount (env : ExecEnv) (t : TxnCtx) (k : Pubkey) : Option Account :=
  let fromTxn : Option Account := do
    let i ← t.keys.findIdx? (· = k)
    let a ← t.accounts[i]?
    if a.lamports ≠ 0 then some a else none
  match fromTxn with
  | some a => some a
  | none =>
    match env.executables.find? (·.1 = k) with
    | some (_, a) => if a.lamports = 0 then none else some a
    | none => none

/-! ## Running a BPF program -/

/-- Dispatch a VM syscall to its implementation.  `invoke` runs the
instructions the program invokes. -/
def syscallHandler (f : FeatureSet) (memCfg : MemCfg) (invoke : Invoker) :
    SyscallHandler InvokeCtx :=
  fun key s ctx =>
    match syscallByKey f false (UInt32.ofNat key.toNat) with
    | none => .error (.syscallError .syscall) s ctx
    | some name =>
      match Sys.byName? invoke name with
      | none => .error (.syscallError .syscall) s { ctx with unmodelled := some s!"syscall {name}" }
      | some sc =>
        let (res, st) := Sys.invoke sc { vm := s, ctx, memCfg }
        match res with
        | .ok () => .ok st.vm st.ctx
        | .error e => .error (.syscallError e) st.vm st.ctx

/-- With `virtual_address_space_adjustments`, an access violation inside an
account's data region becomes an account error (Firedancer `bpf_execute`). -/
def remapAccessViolation (sr : Serialized) (t : TxnCtx) (instr : InstrInfo)
    (isDeprecated : Bool) (vaddr len : Nat) (store : Bool) : Option InstrError := Id.run do
  for i in [0:instr.accounts.size] do
    let m := sr.metas[i]!
    let some ri := m.regionIdx | continue
    let some mreg := sr.regions[ri]? | continue
    let start := inputRegionStart.toNat + mreg.vaddrOffset + mreg.regionSz
    let stop := Elf.satAdd start m.originalDataLen
    let stop := if isDeprecated then stop else Elf.satAdd stop maxPermittedDataIncrease
    if start ≤ vaddr && vaddr ≤ stop && Elf.satAdd vaddr len ≤ stop then
      return some <| match t.canDataBeChanged instr i with
        | .error e => if store then e else .accountDataTooSmall
        | .ok () => .invalidRealloc
  return none

/-- Firedancer `bpf_execute`: serialize, run the VM, interpret the result and
deserialize. -/
def bpfExecute (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat)
    (l : Elf.Loaded) (isDeprecated : Bool) : InstrOutcome := Id.run do
  let f := env.features
  let cfg : SerializeCfg :=
    { vasAdjust := f.active .virtual_address_space_adjustments
      directMapping := f.active .account_data_direct_mapping
      directAccountPointers := f.active .direct_account_pointers_in_program_input }
  let sr ← match serializeParameters cfg t instr isDeprecated with
    | .ok sr => pure sr
    | .error e => return { txn := t, cu, result := .error e }
  let hc := heapCost env.heapSize
  if hc > cu then return { txn := t, cu := 0, result := .error .programEnvironmentSetupFailure }
  let cu := cu - hc
  if env.heapSize > heapMax then
    return { txn := t, cu, result := .error .programEnvironmentSetupFailure }
  let p := l.toProgram f
  let mem : Memory :=
    { rodata := l.image.extract 0 l.rodataSz
      stack := ByteArray.mk (Array.replicate stackMax 0)
      heap := ByteArray.mk (Array.replicate env.heapSize 0)
      input := sr.inputRegions t instr
      resizeDelta := t.resizeDelta }
  let r2 := if f.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0
  let s := p.initState cu mem (BitVec.ofNat 64 r2)
  let ctx : InvokeCtx :=
    { features := f, txn := t, instr, isDeprecated, sysvars := env.sysvars
      accMetas := sr.metas, regions := sr.regions }
  match run p (syscallHandler f p.memCfg invoke) s ctx with
  | .exit s' ctx' =>
    let t := pullAccounts sr.regions instr ctx'.txn s'.mem
    let cu := s'.cu
    let status := (s'.getReg 0).toNat
    if status ≠ 0 then return { txn := t, cu, result := .error (programError status) }
    let buf := sr.bufferAfter s'.mem.input
    match deserializeParameters cfg t instr isDeprecated sr.preLens buf with
    | .ok t => return { txn := t, cu, result := .ok () }
    | .error e => return { txn := t, cu, result := .error e }
  | .fault flt s' ctx' =>
    let t := pullAccounts sr.regions instr ctx'.txn s'.mem
    if let some gap := ctx'.unmodelled then
      return { txn := t, cu := s'.cu, result := .error .programFailedToComplete, unmodelled := gap }
    let isSyscallErr := match flt with | .syscallError _ => true | _ => false
    let cu := if f.active .deplete_cu_meter_on_vm_failure && !isSyscallErr then 0 else s'.cu
    let av : Option (Nat × Nat × Bool) := match flt with
      | .accessViolation v n st => some (v.toNat, n, st)
      | .syscallError (.accessViolation v n st) => some (v, n, st)
      | _ => none
    if cfg.vasAdjust then
      if let some (v, n, st) := av then
        if let some e := remapAccessViolation sr t instr isDeprecated v n st then
          return { txn := t, cu, result := .error e }
    match flt with
    | .syscallError (.instr e) => return { txn := t, cu, result := .error e }
    | _ => return { txn := t, cu, result := .error .programFailedToComplete }

/-- Charge compute units (Firedancer `fd_executor_consume_cus`). -/
def consumeCu (cu cost : Nat) : Except Nat Nat := if cost > cu then .error 0 else .ok (cu - cost)

/-- `UPGRADEABLE_LOADER_COMPUTE_UNITS` etc. -/
def upgradeableLoaderUnits : Nat := 2370
def defaultLoaderUnits : Nat := 570
def deprecatedLoaderUnits : Nat := 1140
/-- Compute budget program cost (`DEFAULT_COMPUTE_UNITS`). -/
def computeBudgetUnits : Nat := 150

/-- Firedancer `fd_bpf_loader_program_execute`. -/
def bpfLoaderExecute (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo)
    (cu : Nat) : InstrOutcome := Id.run do
  let unsupported (cu : Nat) : InstrOutcome := { txn := t, cu, result := .error .unsupportedProgramId }
  let some programKey := t.programKey? instr | return unsupported cu
  let some prog := t.accounts[instr.programIdx]? | return unsupported cu
  -- Loader management instructions.
  if prog.owner = Pubkey.nativeLoader then
    if programKey = Pubkey.bpfLoaderUpgradeable then
      match consumeCu cu upgradeableLoaderUnits with
      | .error cu => return { txn := t, cu, result := .error .computationalBudgetExceeded }
      | .ok cu =>
        return { txn := t, cu, result := .error .unsupportedProgramId
                 unmodelled := some "upgradeable loader instruction" }
    let cost := if programKey = Pubkey.bpfLoader then defaultLoaderUnits
      else if programKey = Pubkey.bpfLoaderDeprecated then deprecatedLoaderUnits else 0
    match consumeCu cu cost with
    | .error cu => return { txn := t, cu, result := .error .computationalBudgetExceeded }
    | .ok cu => return unsupported cu
  let isDeprecated := prog.owner = Pubkey.bpfLoaderDeprecated
  -- An upgradeable program executes the ELF of its program-data account,
  -- which must not have been (re)deployed in the current slot.
  let progdata? : Option Account ←
    if prog.owner = Pubkey.bpfLoaderUpgradeable then
      match LoaderState.decode prog.data with
      | some (.program pd) =>
        match env.executableAccount t pd with
        | none => pure none
        | some pda =>
          if pda.data.size < programdataMetadataSize then pure none
          else match LoaderState.decode pda.data with
            | some (.programData slot _) => pure (if slot ≥ env.slot then none else some pda)
            | _ => pure none
      | _ => pure none
    else pure (some prog)
  let some progdata := progdata? | return unsupported cu
  let some l := loadProgram env.features progdata | return unsupported cu
  return bpfExecute invoke env t instr cu l isDeprecated

/-- Run the program an instruction names (Firedancer
`fd_executor_lookup_native_program` and the dispatch in `fd_execute_instr`).
`invoke` runs the instructions that program invokes. -/
def dispatch (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat) :
    InstrOutcome :=
  let unsupported : InstrOutcome := { txn := t, cu, result := .error .unsupportedProgramId }
  match t.programKey? instr, t.accounts[instr.programIdx]? with
  | some key, some prog =>
    if precompiles.contains key then { unsupported with unmodelled := some "precompile" }
    else
      -- A builtin is named by its own key, a BPF program by its loader.
      let lookup := if prog.owner = Pubkey.nativeLoader then some key
        else if bpfLoaders.contains prog.owner || prog.owner = Pubkey.loaderV4 then some prog.owner
        else none
      match lookup with
      | none => unsupported
      | some k =>
        -- Builtins (not precompiles) start with empty return data.
        let t' := { t with returnData := {} }
        if bpfLoaders.contains k then bpfLoaderExecute invoke env t' instr cu
        else if k = Pubkey.computeBudgetProgram then
          match consumeCu cu computeBudgetUnits with
          | .error cu => { txn := t', cu, result := .error .computationalBudgetExceeded }
          | .ok cu => { txn := t', cu, result := .ok () }
        else if k = Pubkey.systemProgram then
          match consumeCu cu System.computeUnits with
          | .error cu => { txn := t', cu, result := .error .computationalBudgetExceeded }
          | .ok cu =>
            let senv : System.Env :=
              { sysvars := env.sysvars, lastBlockhash := env.lastBlockhash
                allowPrefund := env.features.active .create_account_allow_prefund }
            let (res, (t'', _)) := (System.execute senv instr.data).run.run (t', instr)
            { txn := t'', cu, result := res }
        else if k = Pubkey.voteProgram then { unsupported with unmodelled := some "vote program" }
        else if k = Pubkey.zkElGamalProofProgram then
          { unsupported with unmodelled := some "zk elgamal proof program" }
        else unsupported
  | _, _ => unsupported

/-- Firedancer `fd_execute_instr`: push the instruction, run its program,
pop it.  `free` bounds the instruction stack slots still available: the
program's own invocations run with one fewer. -/
def executeInstrN : (free : Nat) → ExecEnv → TxnCtx → InstrInfo → Nat → InstrOutcome
  | 0, _, t, instr, cu =>
    -- The stack is full: pushing fails, with a call depth error at the latest.
    match t.push instr with
    | .error e => { txn := t, cu, result := .error e }
    | .ok _ => { txn := t, cu, result := .error .callDepth }
  | free + 1, env, t, instr, cu =>
    match t.push instr with
    | .error e => { txn := t, cu, result := .error e }
    | .ok t =>
      let o := dispatch (executeInstrN free env) env t instr cu
      let (t', balanced) := o.txn.pop
      -- The pop error is reported only if the instruction otherwise
      -- succeeded.
      match o.result, balanced with
      | .ok (), .error e => { o with txn := t', result := .error e }
      | _, _ => { o with txn := t' }

/-- Execute an instruction on top of the current instruction stack.  The
instruction is already in the trace (`TxnCtx.beginTopLevel` for a
top-level instruction; the invoke syscalls for theirs). -/
def executeInstr (env : ExecEnv) : Invoker := fun t instr cu =>
  executeInstrN (maxInstructionStackDepth - t.stack.length) env t instr cu

/-- Execute top-level instruction number `index` of a transaction. -/
def executeTopLevel (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat) (index : Nat) :
    InstrOutcome :=
  executeInstr env (t.beginTopLevel instr index) instr cu

end Svm
