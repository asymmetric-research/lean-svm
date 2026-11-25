import Svm.Spec.Syscall.Table
import Svm.Spec.Loader.Elf
import Svm.Spec.Sbpf.Verify
import Svm.Spec.Runtime.AccountRegions
import Svm.Spec.Runtime.Deserialize
import Svm.Spec.Runtime.LoaderState
import Svm.Spec.Program.System
import Svm.Spec.Program.LoaderV3
import Svm.Spec.Program.Vote
import Svm.Spec.Program.Precompile
import Svm.Spec.Program.ZkElGamal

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
stops execution with a modelling gap, not a protocol fault.
-/

namespace Svm

/-- Execution environment of a transaction: what it can read but does not
own. -/
structure ExecEnv where
  features : FeatureSet
  sysvars : SysvarCache
  epochStakes : EpochStakes
  slot : Nat
  /-- Program-data accounts the transaction loaded for execution
  (Firedancer `txn_out->accounts.executable`). -/
  executables : Array (Pubkey × Account) := #[]
  /-- Requested heap size (compute budget). -/
  heapSize : Nat := heapDefault
  /-- Newest entry of the blockhash queue: hash and lamports per signature. -/
  lastBlockhash : ByteArray × Nat := (ByteArray.mk (Array.replicate 32 0), 0)
  /-- Slot of the migration to Alpenglow, once its genesis certificate
  account exists (Firedancer `fd_alpenglow_migration_slot`). -/
  alpenglowMigrationSlot : Option Nat := none

/-- `FD_VM_HEAP_MAX`. -/
def heapMax : Nat := 256 * 1024

/-- The heap is charged by the page (`calculate_heap_cost`'s `KIBIBYTE_MUL_PAGES`). -/
def heapCostPage : Nat := 32 * 1024

/-- `FD_VM_HEAP_COST`: compute units per page. -/
def heapPageCost : Nat := 8

/-- Firedancer `calculate_heap_cost`: every page beyond the first. -/
def heapCost (heapSize : Nat) : Nat := ((heapSize + heapCostPage - 1) / heapCostPage - 1) * heapPageCost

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
  | 0, code => .custom (UInt32.ofNat code)
  | _, _ => .invalidError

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
      | none => .gap (.syscall name) s ctx
      | some sc =>
        let (res, st) := Sys.invoke sc { vm := s, ctx, memCfg }
        match res with
        | .ok () => .ok st.vm st.ctx
        | .error (.failed e) => .error (.syscallError e) st.vm st.ctx
        | .error (.gap g) => .gap g st.vm st.ctx

/-- With `virtual_address_space_adjustments`, an access violation inside an
account's data region becomes an account error (Firedancer `bpf_execute`). -/
def remapAccessViolation (sr : Serialized) (t : TxnCtx) (instr : InstrInfo)
    (isDeprecated : Bool) (vaddr len : Nat) (store : Bool) : Option InstrError := Id.run do
  for i in [0:instr.accounts.size] do
    let m := sr.metas.getD i default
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

/-- Account mapping selected by the loader's active features. -/
def SerializeCfg.ofFeatures (f : FeatureSet) : SerializeCfg :=
  { vasAdjust := f.active .virtual_address_space_adjustments
    directMapping := f.active .account_data_direct_mapping
    directAccountPointers := f.active .direct_account_pointers_in_program_input }

/-- Interpret a returning VM's status and apply the account loader's writeback. -/
@[inline] def bpfReturn (cfg : SerializeCfg) (sr : Serialized) (t : TxnCtx) (instr : InstrInfo)
    (isDeprecated : Bool) (s : VmState) : InstrOutcome := Id.run do
  let t := pullAccounts sr.regions instr t s.mem
  let cu := s.cu
  let status := (s.getReg 0).toNat
  if status ≠ 0 then return { txn := t, cu, result := .error (programError status) }
  let buf := sr.bufferAfter s.mem.input
  let (result, t) := deserializeParameters cfg t instr isDeprecated sr.preLens buf
  return { txn := t, cu, result := .ofExcept result }

/-- Firedancer `bpf_execute`: serialize, run the VM, interpret the result and
deserialize. -/
def bpfExecute (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat)
    (rp : ReadyProgram) (isDeprecated : Bool) : InstrOutcome := Id.run do
  let l := rp.loaded
  let f := env.features
  let cfg := SerializeCfg.ofFeatures f
  let sr ← match serializeParameters cfg t instr isDeprecated with
    | .ok sr => pure sr
    | .error e => return { txn := t, cu, result := .error e }
  let hc := heapCost env.heapSize
  if hc > cu then return { txn := t, cu := 0, result := .error .programEnvironmentSetupFailure }
  let cu := cu - hc
  if env.heapSize > heapMax then
    return { txn := t, cu, result := .error .programEnvironmentSetupFailure }
  let p := rp.program
  let mem : Memory :=
    { rodata := l.image.extract 0 l.rodataSz
      stack := ByteArray.mk (Array.replicate stackMax 0)
      heap := ByteArray.mk (Array.replicate env.heapSize 0)
      input := sr.inputRegions t instr
      resizeDelta := t.resizeDelta }
  -- SIMD-0321: point r2 at the instruction bytes, past their length prefix.
  let r2 := if f.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0
  let s := p.initState cu mem (UInt64.ofNat r2)
  let ctx : InvokeCtx :=
    { features := f, txn := t, instr, isDeprecated, sysvars := env.sysvars
      epochStakes := env.epochStakes, accMetas := sr.metas, regions := sr.regions }
  match run p (syscallHandler f p.memCfg invoke) s ctx with
  | .exit s' ctx' => return bpfReturn cfg sr ctx'.txn instr isDeprecated s'
  | .gap g s' _ => return { txn := t, cu := s'.cu, result := .gap g }
  | .fault flt s' ctx' =>
    let t := pullAccounts sr.regions instr ctx'.txn s'.mem
    let isSyscallErr := match flt with | .syscallError _ => true | _ => false
    -- SIMD-0182: a VM fault exhausts the meter; a syscall error keeps the actual remainder.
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

/-- Select the account containing a BPF program's ELF. An upgradeable program
uses its program-data account and cannot execute an image deployed in this slot. -/
def ExecEnv.bpfImage? (env : ExecEnv) (t : TxnCtx) (prog : Account) : Option Account :=
  if prog.owner = Pubkey.bpfLoaderUpgradeable then
    match LoaderState.decode prog.data with
    | some (.program pd) =>
      match env.executableAccount t pd with
      | none => none
      | some pda =>
        if pda.data.size < programdataMetadataSize then none
        else match LoaderState.decode pda.data with
          | some (.programData slot _) => if slot ≥ env.slot then none else some pda
          | _ => none
    | _ => none
  else some prog

/-- Load the selected image under the execution features, then run it. -/
def executeImage (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo)
    (cu : Nat) (image : Account) (deprecated : Bool) : InstrOutcome :=
  match readyProgram env.features image with
  | none => { txn := t, cu, result := .error .unsupportedProgramId }
  | some rp => bpfExecute invoke env t instr cu rp deprecated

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
        let lenv : LoaderV3.Env := { features := env.features, slot := env.slot, sysvars := env.sysvars, invoke }
        let (result, s) := ((LoaderV3.process instr lenv).run).run { txn := t, cu }
        return { txn := s.txn, cu := s.cu, result := .ofHost result }
    -- SIMD-0093 disables Loader v2 management instructions, not execution
    -- of programs already owned by Loader v2 (the image path below).
    let cost := if programKey = Pubkey.bpfLoader then defaultLoaderUnits
      else if programKey = Pubkey.bpfLoaderDeprecated then deprecatedLoaderUnits else 0
    match consumeCu cu cost with
    | .error cu => return { txn := t, cu, result := .error .computationalBudgetExceeded }
    | .ok cu => return unsupported cu
  let isDeprecated := prog.owner = Pubkey.bpfLoaderDeprecated
  let some progdata := env.bpfImage? t prog | return unsupported cu
  return executeImage invoke env t instr cu progdata isDeprecated

/-- Run the program an instruction names (Firedancer
`fd_executor_lookup_native_program` and the dispatch in `fd_execute_instr`).
`invoke` runs the instructions that program invokes. -/
def dispatch (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat) :
    InstrOutcome :=
  let unsupported : InstrOutcome := { txn := t, cu, result := .error .unsupportedProgramId }
  match t.programKey? instr, t.accounts[instr.programIdx]? with
  | some key, some prog =>
    -- SIMD-0159 supersedes the pre-execution timing in SIMD-0152:
    -- verification fails at this instruction, after admission and fee payment.
    if precompiles.contains key then
      { txn := t, cu, result := .ofExcept (Precompile.execute key t instr.data) }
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
            { txn := t'', cu, result := .ofExcept res }
        else if k = Pubkey.voteProgram then
          -- Every Firedancer entry point sets the bank's rent from the rent
          -- sysvar.
          let venv : Vote.Env :=
            { features := env.features, sysvars := env.sysvars
              bankRent := env.sysvars.rent.getD {}
              alpenglowMigrated := env.alpenglowMigrationSlot.isSome }
          let (result, s) := ((Vote.process instr venv).run).run { txn := t', cu }
          { txn := s.txn, cu := s.cu, result := .ofHost result }
        else if k = Pubkey.zkElGamalProofProgram then
          ZkElGamal.execute env.features t' instr cu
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

-- Realize the recursion equations in their defining module. Independent
-- refinements and proofs can then import the same generated eliminators.
section
attribute [local simp] executeInstrN
end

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
