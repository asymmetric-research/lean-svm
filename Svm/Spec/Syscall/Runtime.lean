import Svm.Spec.Syscall.Ctx

/-!
# Sysvar, return-data, stack-height and instruction-trace syscalls

Models: Firedancer `src/flamenco/vm/syscall/fd_vm_syscall_runtime.c`.
Agave: `syscalls/src/sysvar.rs`, `syscalls/src/lib.rs`.
-/

namespace Svm.Sys

/-- `FD_VM_SYSVAR_BASE_COST`. -/
def sysvarBaseCost : Nat := 100

/-- `FD_VM_RETURN_DATA_MAX`. -/
def returnDataMax : Nat := 1024

/-- Checks shared by the typed sysvar getters, in Firedancer's order:
charge, reject the deprecated loader, reject an output pointer into the
input region when `syscall_parameter_address_restrictions` is active, then
translate the output. SIMD-0459 describes a stack/heap range; Firedancer
`fd_vm_syscall_runtime.c` and Agave `syscalls/src/sysvar.rs` check the
input-region upper bound here and leave lower addresses to normal translation. -/
def sysvarOut (out align sz cost : Nat) (isSlice : Bool := false) : SysM (Option Loc) := do
  charge cost
  let ctx ← getCtx
  if ctx.isDeprecated then fail .syscall
  if ctx.features.active .syscall_parameter_address_restrictions ∧ out ≥ inputRegionStart.toNat then
    fail .syscall
  let [l] ← translateMut [{ vaddr := out, align, sz, isSlice }] | fail .syscall
  return l

/-- `sol_get_clock_sysvar`: the 40-byte bincode image is also the VM
layout. -/
def getClock : Syscall := fun out _ _ _ _ => do
  let l ← sysvarOut out 8 40 (sysvarBaseCost + 40)
  let some c := (← getCtx).sysvars.clock | fail (.instr .unsupportedSysvar)
  writeSlice l (c.extract 0 40)
  setR0 0

/-- `sol_get_epoch_schedule_sysvar`: bincode (8,8,1,8,8) to the padded
40-byte VM struct. -/
def getEpochSchedule : Syscall := fun out _ _ _ _ => do
  let l ← sysvarOut out 8 40 (sysvarBaseCost + 40)
  let some b := (← getCtx).sysvars.epochSchedule | fail (.instr .unsupportedSysvar)
  writeSlice l (b.extract 0 16 ++ b.extract 16 17 ++ zeros 7 ++ b.extract 17 33)
  setR0 0

/-- `sol_get_rent_sysvar`: bincode (8,8,1) to the padded 24-byte VM
struct. -/
def getRent : Syscall := fun out _ _ _ _ => do
  let l ← sysvarOut out 8 24 (sysvarBaseCost + 24)
  let some b := (← getCtx).sysvars.rent | fail (.instr .unsupportedSysvar)
  writeSlice l (b.extract 0 17 ++ zeros 7)
  setR0 0

/-- SIMD-0047: copy the cached last restart slot as a little-endian u64. -/
def getLastRestartSlot : Syscall := fun out _ _ _ _ => do
  let l ← sysvarOut out 8 8 (sysvarBaseCost + 8)
  let some b := (← getCtx).sysvars.lastRestartSlot | fail (.instr .unsupportedSysvar)
  writeSlice l (b.extract 0 8)
  setR0 0

/-- `sol_get_epoch_rewards_sysvar`: the 81-byte bincode image padded to the
96-byte, 16-aligned VM struct.  Translated with a plain store, not
`translateMut`. -/
def getEpochRewards : Syscall := fun out _ _ _ _ => do
  charge (sysvarBaseCost + 96)
  let ctx ← getCtx
  if ctx.isDeprecated then fail .syscall
  if ctx.features.active .syscall_parameter_address_restrictions ∧ out ≥ inputRegionStart.toNat then
    fail .syscall
  let l ← st out 16 96
  let some b := ctx.sysvars.epochRewards | fail (.instr .unsupportedSysvar)
  writeBytes l (b.extract 0 EpochRewardsSysvar.byteSize ++ zeros (96 - EpochRewardsSysvar.byteSize))
  setR0 0

/-- SIMD-0133 `sol_get_epoch_stake`: total stake for a null address, else the stake
of the given vote account. -/
def getEpochStake : Syscall := fun vaddr _ _ _ _ => do
  let key ← if vaddr = 0 then do
      charge syscallBaseCost
      pure none
    else do
      charge (memOpBaseCost + syscallBaseCost)
      let l ← ld vaddr 1 32
      let some k := Pubkey.ofBytes? (← readBytes l 32) | fail .syscall
      pure (some k)
  let some stake := (← getCtx).epochStakes.get? key | throw (.gap .epochStake)
  setR0 stake

/-- SIMD-0127 `sol_get_sysvar`: copy `sz` bytes at `offset` of a sysvar's account
data.  Returns 2 for an unknown or absent sysvar, 1 if the range is out of
bounds. -/
def getSysvar : Syscall := fun idVaddr out offset sz _ => do
  let l ← sysvarOut out 1 sz (satAdd sysvarBaseCost (max (sz / cpiBytesPerUnit) memOpBaseCost))
    (isSlice := true)
  let idLoc ← ld idVaddr 1 32
  let id ← readBytes idLoc 32
  if offset + sz > u64Max then fail (.instr .arithmeticOverflow)
  let sv := (← getCtx).sysvars
  let data? : Option ByteArray :=
    if id = Pubkey.sysvarClock.bytes then sv.clock
    else if id = Pubkey.sysvarEpochSchedule.bytes then sv.epochSchedule
    else if id = Pubkey.sysvarEpochRewards.bytes then sv.epochRewards
    else if id = Pubkey.sysvarRent.bytes then sv.rent
    else if id = Pubkey.sysvarSlotHashes.bytes then sv.slotHashes
    else if id = Pubkey.sysvarStakeHistory.bytes then sv.stakeHistory
    else if id = Pubkey.sysvarLastRestartSlot.bytes then sv.lastRestartSlot
    else none
  match data? with
  | none => setR0 2
  | some data =>
    if offset + sz > data.size then setR0 1
    else
      writeSlice l (data.extract offset (offset + sz))
      setR0 0

/-- `sol_get_stack_height`. -/
def getStackHeight : Syscall := fun _ _ _ _ _ => do
  charge syscallBaseCost
  setR0 (← getCtx).txn.stackHeight

/-- The instruction `sol_get_processed_sibling_instruction` reports for
`index`: among the instructions already started at the current stack height
under the current parent, the `index`-th most recent one before the
current instruction. -/
def processedSibling? (t : TxnCtx) (index : Nat) : Option InstrInfo :=
  let height := t.stackHeight
  -- Newest first; `n` counts the entries at this height seen so far, the
  -- first being the current instruction.
  let rec go : List TraceEntry → Nat → Option InstrInfo
    | [], _ => none
    | e :: rest, n =>
      if e.stackHeight < height then none
      else if e.stackHeight = height then
        if index + 1 = n then some e.instr else go rest (n + 1)
      else go rest n
  go t.trace.toList.reverse 0

/-- `sol_get_processed_sibling_instruction`: r0 = 1 if there is such an
instruction.  It is copied out only if the caller's header already has its
data and account counts; otherwise the header receives them. -/
def getProcessedSiblingInstruction : Syscall :=
  fun index headerVaddr programIdVaddr dataVaddr accountsVaddr => do
    charge syscallBaseCost
    let t := (← getCtx).txn
    match processedSibling? t index with
    | none => setR0 0
    | some instr =>
      let header : Query := { vaddr := headerVaddr, align := 8, sz := 16, isSlice := false }
      let [some h] ← translateMut [header] | fail .syscall
      let raw ← readBytes h 16
      let dataLen := u64At raw 0
      let accountsLen := u64At raw 8
      if dataLen = instr.data.size ∧ accountsLen = instr.accounts.size then
        let [some p, d, a, _] ← translateMut
            [{ vaddr := programIdVaddr, align := 1, sz := 32, isSlice := false },
             { vaddr := dataVaddr, align := 1, sz := dataLen, isSlice := true },
             { vaddr := accountsVaddr, align := 1, sz := satMul accountsLen 34, isSlice := true },
             header]
          | fail .syscall
        let some programId := t.programKey? instr | fail (.instr .missingAccount)
        writeBytes p programId.bytes
        writeSlice d instr.data
        -- Rust `AccountMeta`: key, is_signer, is_writable.
        let mut metas := ByteArray.empty
        for ia in instr.accounts do
          let some key := t.keys[ia.indexInTxn]? | fail (.instr .missingAccount)
          let flag (b : Bool) : UInt8 := if b then 1 else 0
          metas := metas ++ key.bytes ++ ByteArray.mk #[flag ia.isSigner, flag ia.isWritable]
        writeSlice a metas
      else
        let m ← getMem
        setMem ((m.store h 8 (UInt64.ofNat instr.data.size)).store ⟨h.region, h.off + 8⟩ 8
          (UInt64.ofNat instr.accounts.size))
      setR0 1

/-- `sol_get_return_data`: copies up to `sz` bytes and the id of the
program that set them; returns the full length. -/
def getReturnData : Syscall := fun vaddr sz pidVaddr _ _ => do
  charge syscallBaseCost
  let rd := (← getCtx).txn.returnData
  let length := min rd.data.size sz
  if length ≠ 0 then
    charge (satAdd length 32 / cpiBytesPerUnit)
    let [d, some p] ← translateMut
        [{ vaddr := vaddr, align := 1, sz := length, isSlice := true },
         { vaddr := pidVaddr, align := 1, sz := 32, isSlice := false }]
      | fail .syscall
    writeSlice d (rd.data.extract 0 length)
    writeBytes p rd.programId.bytes
  setR0 rd.data.size

/-- `sol_set_return_data`. -/
def setReturnData : Syscall := fun src sz _ _ _ => do
  charge (satAdd syscallBaseCost (sz / cpiBytesPerUnit))
  if sz > returnDataMax then fail .syscall
  let l ← sliceLd src 1 sz
  let data ← readSlice l sz
  let ctx ← getCtx
  let some programId := ctx.txn.programKey? ctx.instr | fail (.instr .missingAccount)
  modifyCtx fun c => { c with txn := { c.txn with returnData := { programId, data } } }
  setR0 0

end Svm.Sys
