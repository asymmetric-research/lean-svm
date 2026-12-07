import Svm.Spec
import Svm.Conformance.FdHash

/-!
# Observable-equivalence contract

Two modelled executions agree at a given boundary when their projections
below are equal for the same inputs and requested fields. The bare VM hides
fault details; the solfuzz instruction, syscall, transaction and block
formats each expose different effects. Byte hashes are fixture observations,
not a claim of byte-for-byte equality. A modelling gap is not a runtime error.
-/

namespace Svm.Conformance

inductive Status where
  | gap (reason : Gap)
  | ok
  | fault
  | verifyFail
  deriving DecidableEq, Repr

/-- Observable result of verifying and running one program. -/
structure VmObservable where
  status : Status
  /-- r0 on success, 0 otherwise. -/
  r0 : U64
  /-- Compute units left; 0 for a program that failed verification. -/
  cu : Nat
  deriving DecidableEq, Repr

def observe {σ : Type} (p : Program) (h : SyscallHandler σ) (s : VmState) (env : σ) :
    VmObservable :=
  match verify p with
  | .error _ => { status := .verifyFail, r0 := 0, cu := 0 }
  | .ok () =>
    match run p h s env with
    | .exit s' _ => { status := .ok, r0 := s'.getReg 0, cu := s'.cu }
    | .gap g _ _ => { status := .gap g, r0 := 0, cu := 0 }
    | .fault _ s' _ => { status := .fault, r0 := 0, cu := s'.cu }

/-! ## Instruction and transaction effects -/

structure AccountObservable where
  lamports : Nat
  dataHash : Nat
  executable : Bool
  owner : ByteArray
  deriving DecidableEq

private def observeAccount (a : Account) (clearData : Bool) : AccountObservable :=
  ⟨a.lamports, if clearData then 0 else (solfuzzHash a.data).toNat, a.executable, a.owner.bytes⟩

/-- On a metered-out failure under VAS adjustments the fixture reports zero
in place of the post-execution account data hash. Other fields remain exact. -/
private def clearAccountData (features : FeatureSet) (cu : Nat) (failed : Bool) :=
  features.active .virtual_address_space_adjustments && cu == 0 && failed

structure InstructionCode where
  code : Nat := 0
  custom : Nat := 0
  deriving DecidableEq, Repr

/-- Precompiles report the instruction error but not its custom value on
invocation. Transaction admission can report the custom value before invocation. -/
private def instructionCode (e : InstrError) (hideCustom : Bool) : InstructionCode :=
  ⟨e.code, match e with | .custom c => if hideCustom then 0 else c.toNat | _ => 0⟩

structure InstrObservable where
  result : InstructionCode
  cu : Nat
  returnDataHash : Nat
  accounts : Array AccountObservable
  deriving DecidableEq

/-- All input accounts, in fixture order, including unchanged non-message accounts. -/
def observeInstr (features : FeatureSet) (program : Pubkey) (inputs : Array (Pubkey × Account))
    (o : InstrOutcome) : Except Gap InstrObservable := do
  let result ← match o.result with
    | .gap g => throw g
    | .ok () => pure ({} : InstructionCode)
    | .error e => pure (instructionCode e (precompiles.contains program))
  let clear := clearAccountData features o.cu (result.code != 0)
  let accounts := inputs.map fun (k, original) =>
    let a := match o.txn.keys.findIdx? (· == k) with
      | some i => o.txn.accounts[i]!
      | none => original
    observeAccount a clear
  return ⟨result, o.cu, (solfuzzHash o.txn.returnData.data).toNat, accounts⟩

abbrev KeyedAccount := ByteArray × AccountObservable

structure TxnObservable where
  txnError : Nat
  instruction : InstructionCode
  instructionIndex : Nat
  loadedDataSize : Nat
  fees : Nat × Nat
  /-- Inclusion exposes consumed CU and return-data hash, including on failure. -/
  execution : Option (Nat × Nat)
  modified : Array KeyedAccount
  rollback : Array KeyedAccount
  deriving DecidableEq

/-- The payer precedes the advanced nonce in rollback effects. When the nonce
is itself the payer, only its advanced, fee-adjusted state is reported. -/
private def rollbackAccounts (paid : PaidTxn) : Array KeyedAccount :=
  let a := paid.admitted
  let row (i : Nat) (acct : Account) := (a.keys[i]!.bytes, observeAccount acct false)
  let payer := if (a.nonce.map (·.index)) == some 0 then #[]
    else #[row 0 {a.before[0]! with lamports := paid.feePayerLamports}]
  match a.nonce with
  | none => payer
  | some n =>
    let old := a.before[n.index]!
    let lamports := if n.index == 0 then paid.feePayerLamports else old.lamports
    payer.push (row n.index {old with data := n.advancedData, lamports})

/-- `executeTxn` returns a `Gap` when execution is undefined. Included
outcomes report metering even if no instruction ran. -/
def observeTxn (features : FeatureSet) (tx : Txn) (o : TxnOutcome) : TxnObservable :=
  let (instruction, idx) := match o.error with
    | some (.instructionError i e) =>
      let hideCustom := o.admitted?.any fun (a : Admitted) =>
        (tx.instrs[i]?.bind fun ix => a.keys[ix.programIdx]?).any precompiles.contains
      (instructionCode e hideCustom, i)
    | _ => ({}, 0)
  let view : TxnObservable :=
    { txnError := (o.error.map TxnError.code).getD 0, instruction, instructionIndex := idx
      loadedDataSize := o.loadedAccountsDataSize, fees := (o.signatureFee, o.priorityFee)
      execution := none, modified := #[], rollback := #[] }
  let emptyHash := (solfuzzHash ByteArray.empty).toNat
  match o with
  | .rejected _ => view
  | .noop a _ => { view with execution := some (a.budget.unitLimit, emptyHash) }
  | .feesOnly paid .. => { view with execution := some (0, emptyHash), rollback := rollbackAccounts paid }
  | .executed r err =>
    let a := r.admitted
    let clear := clearAccountData features r.cuLeft err.isSome
    let modified := (Array.range a.keys.size).filterMap fun i =>
      if a.writable.getD i false then some (a.keys[i]!.bytes, observeAccount r.after[i]! clear) else none
    { view with execution := some (a.budget.unitLimit - r.cuLeft, (solfuzzHash r.returnData.data).toNat), modified
                rollback := if err.isSome then rollbackAccounts r.toPaidTxn else #[] }

/-! ## Standalone syscall effects -/

structure SyscallFault where
  kind : Nat
  /-- Only instruction errors have portable numeric codes. -/
  instructionCode : Option Nat
  deriving DecidableEq, Repr

/-- Interpret the two error fields in a solfuzz syscall result. -/
def syscallFault? (code kind : Nat) : Option SyscallFault :=
  if code == 0 then none else some ⟨kind, if kind == 3 then some code else none⟩

structure SyscallObservable where
  fault : Option SyscallFault
  r0 : Nat
  cu : Nat
  frames : Nat
  heapHash : Nat
  stackHash : Nat
  rodataHash : Nat
  regions : Array (Nat × Nat × Bool)
  deriving DecidableEq

def observeSyscall (res : Except (Halt SyscallErr) Unit) (s : SysState) : Except Gap SyscallObservable := do
  let error ← match res with
    | .error (.gap g) => throw g
    | .error (.failed e) => pure (some e)
    | .ok () => pure (match s.ctx.txn.pop.2 with | .error e => some (.instr e) | .ok () => none)
  let fault := error.map fun e => match e with
    | .accessViolation .. => ⟨1, none⟩
    | .syscall => ⟨2, none⟩
    | .instr ie => ⟨3, some ie.code⟩
  -- Only a failing syscall (not a subsequent pop failure) suppresses the
  -- input regions under virtual address space adjustments.
  let m := s.vm.mem
  let regions := if !res.toBool && s.memCfg.vasAdjust then #[] else
    m.input.map fun r => (r.vaddrOffset, (solfuzzHash r.data).toNat, r.writable)
  return ⟨fault, if fault.isSome then 0 else (s.vm.getReg 0).toNat, s.vm.cu, s.vm.frames.length,
    (solfuzzHash m.heap).toNat, (solfuzzHash m.stack).toNat, (solfuzzHash m.rodata).toNat, regions⟩

/-! ## Block effects -/

structure BlockFields where
  cost : Bool := false
  stakes : Array Pubkey := #[]
  leaders : Bool := false

structure StakeObservable where
  vote : ByteArray
  amount : Nat
  activation : Nat
  deactivation : Nat
  observed : Nat
  balance : Nat
  size : Nat
  deriving DecidableEq

/-- The block fixture reads the ushort epoch cache, expanding its sentinel. -/
private def cachedEpoch (epoch : Nat) : Nat :=
  let n := UInt16.ofNat epoch
  if n == 0xffff then Epoch.u64Max else n.toNat

private def observeStake (b : SlotBank) (k : Pubkey) : Option StakeObservable := do
  let s ← Epoch.delegation? k (b.get k)
  return ⟨s.vote.bytes, s.amount, cachedEpoch s.activation, cachedEpoch s.deactivation, s.observed, s.balance, s.size⟩

structure LeaderObservable where
  epoch : Nat
  firstSlot : Nat
  slotCount : Nat
  distinctLeaders : Nat
  scheduleSlotCount : Nat
  digest : ByteArray
  deriving DecidableEq

/-- Hash the sorted distinct node addresses and the rotation indices into
that list, exactly as reported by `fd_solfuzz_block_hash_epoch_leaders`. -/
private def observeLeaders (b : SlotBank) : Option LeaderObservable := do
  let epoch := b.epoch
  let slots := b.epochSchedule.slotsIn epoch
  let ds ← Leaders.draws b.leaderStakes epoch ((slots + 3) / 4)
  let nodes := ds.map (·.node)
  let uniq := ((nodes.toList.mergeSort fun a b => !(b < a)).eraseDups).toArray
  let mapped := nodes.foldl (init := ByteArray.empty) fun acc k =>
    acc ++ Bytes.le 4 ((uniq.findIdx? (· == k)).getD 0)
  let digest (bytes : ByteArray) := Bytes.le 8 (fdHash 0xDEADFACE bytes).toNat
  return ⟨epoch, b.epochSchedule.firstSlotOf epoch, slots, uniq.size, slots,
    digest (uniq.foldl (fun acc k => acc ++ k.bytes) ByteArray.empty) ++ digest mapped⟩

structure BlockEffects where
  capitalization : Nat
  bankHash : ByteArray
  cost : Option Nat
  /-- One slot for each requested stake key, even when its delegation is missing. -/
  stakes : Array (Option StakeObservable)
  /-- `none` for an unrequested or unavailable schedule. An unavailable
  requested schedule cannot be compared to the fixture. -/
  leaders : Option LeaderObservable
  deriving DecidableEq

inductive BlockObservable where
  | rejected
  | committed (effects : BlockEffects)
  deriving DecidableEq

/-- Inclusion, cost and footer failures compare as block
rejections. A gap or an unusable prepare/finalize input yields no observation. -/
def observeBlock (fields : BlockFields) (r : BlockResult BlockOutcome) : Except (Halt BlockError) BlockObservable :=
  match r with
  | .error (.failed .rejected) | .error (.failed .costLimit)
  | .error (.failed .missingFooter) | .error (.failed .invalidRewardCertificate) => .ok .rejected
  | .error e => .error e
  | .ok o => .ok (.committed {
      capitalization := o.bank.capitalization, bankHash := o.bankHash
      cost := if fields.cost then some o.bank.cost.blockCost else none
      stakes := fields.stakes.map (observeStake o.bank)
      leaders := if fields.leaders then observeLeaders o.bank else none })

end Svm.Conformance
