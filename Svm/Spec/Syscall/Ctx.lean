import Svm.Spec.Sbpf.Vm
import Svm.Spec.Runtime.Serialize
import Svm.Spec.Runtime.Sysvar
import Svm.Spec.Runtime.Invoke

/-!
# Syscall environment and memory access rules

Models: Firedancer `src/flamenco/vm/syscall/fd_vm_syscall_macros.h`
(`FD_VM_CU_UPDATE`, `FD_VM_MEM_HADDR_{LD,ST}`, `FD_VM_MEM_SLICE_HADDR_*`,
`FD_VM_TRANSLATE_MUT`).
Agave: `syscalls/src/lib.rs` (`translate`, `translate_slice`,
`translate_mut!`), `program-runtime/src/invoke_context.rs`.

A syscall runs in `SysM`: state is the VM plus the instruction context, and
a failure keeps the state so that the compute units charged before the
failure are still accounted for.
-/

namespace Svm

/-- Stake visible to `sol_get_epoch_stake`. Some fixtures carry the total
but not the T−1 vote-account table. A known table returns zero for a missing key. -/
inductive EpochStakes where
  | unavailable
  | known (total : Nat) (byVote : Option (Pubkey → Nat))

def EpochStakes.get? : EpochStakes → Option Pubkey → Option Nat
  | .known total _, none => some total
  | .known _ (some f), some k => some (f k)
  | _, _ => none

/-- What a syscall can see and change besides the VM. -/
structure InvokeCtx where
  features : FeatureSet
  txn : TxnCtx
  instr : InstrInfo
  /-- The program is owned by the deprecated loader: pointers are not
  alignment-checked. -/
  isDeprecated : Bool
  /-- Bump-allocator high-water mark of `sol_alloc_free_`. -/
  heapSz : Nat := 0
  sysvars : SysvarCache := {}
  /-- Where each instruction account was serialized in the input region
  (Firedancer `vm->acc_region_metas`). -/
  accMetas : Array AccMeta := #[]
  /-- The input regions as serialized, parallel to `Memory.input`. -/
  regions : Array RegionDesc := #[]
  epochStakes : EpochStakes

structure SysState where
  vm : VmState
  ctx : InvokeCtx
  memCfg : MemCfg

abbrev SysM := ExceptT (Halt SyscallErr) (StateM SysState)

namespace Sys

abbrev fail {α} (e : SyscallErr) : SysM α := throw (.failed e)

export Bytes (u64Max)

/-- Rust `isize::MAX`: the largest slice length. -/
def longMax : Nat := 2 ^ 63 - 1

export Bytes (satAdd)
export Bytes (satMul)

/-- `FD_VM_SYSCALL_BASE_COST`. -/
def syscallBaseCost : Nat := 100
/-- `FD_VM_MEM_OP_BASE_COST`. -/
def memOpBaseCost : Nat := 10
/-- `FD_VM_CPI_BYTES_PER_UNIT`. -/
def cpiBytesPerUnit : Nat := 250

/-- Firedancer `FD_VM_CU_UPDATE`: an overdraft zeroes the meter and fails
with `ComputationalBudgetExceeded`. -/
def charge (cost : Nat) : SysM Unit := do
  let s ← get
  if cost > s.vm.cu then
    set { s with vm := { s.vm with cu := 0 } }
    fail (.instr .computationalBudgetExceeded)
  else set { s with vm := { s.vm with cu := s.vm.cu - cost } }

/-- Firedancer `FD_VM_CU_MEM_OP_UPDATE`. -/
def chargeMemOp (sz : Nat) : SysM Unit := charge (max memOpBaseCost (sz / cpiBytesPerUnit))

def setR0 (x : Nat) : SysM Unit :=
  modify fun s => { s with vm := { s.vm with toMachine := s.vm.toMachine.setReg 0 (UInt64.ofNat x) } }

def getCtx : SysM InvokeCtx := return (← get).ctx
def modifyCtx (f : InvokeCtx → InvokeCtx) : SysM Unit := modify fun s => { s with ctx := f s.ctx }
def getMem : SysM Memory := return (← get).vm.mem
def setMem (m : Memory) : SysM Unit :=
  modify fun s => { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem m } }

/-- Pointer alignment is checked unless the program uses the deprecated
loader (Firedancer `fd_vm_is_check_align_enabled`). -/
def checkAlign : SysM Bool := return !(← get).ctx.isDeprecated

/-- Shared tail of the load / store translations: null and alignment. -/
def finishTranslate (l? : Option Loc) (vaddr sz align : Nat) (store : Bool) : SysM Loc := do
  let some l := l? | fail (.accessViolation vaddr sz store)
  -- Firedancer treats host address 0 as failure; only a zero-size access to
  -- an unmapped region at offset 0 produces it.
  if l.region = .unmapped ∧ l.off = 0 then fail (.accessViolation vaddr sz store)
  if (← checkAlign) ∧ (← getMem).hostAddr l % align ≠ 0 then fail .syscall
  return l

/-- `FD_VM_MEM_HADDR_LD`: translate `[vaddr, vaddr+sz)` for reading. -/
def ld (vaddr align sz : Nat) : SysM Loc := do
  if sz > longMax then fail .syscall
  let s ← get
  finishTranslate (s.vm.mem.translate s.memCfg (UInt64.ofNat vaddr) sz false) vaddr sz align false

/-- `fd_vm_mem_touch_st`: the range must be writable; may grow an account
region. -/
def touchSt (vaddr sz : Nat) : SysM Unit := do
  let s ← get
  let mem := s.vm.mem.growForWrite s.memCfg (UInt64.ofNat vaddr) sz
  setMem mem
  match mem.translate s.memCfg (UInt64.ofNat vaddr) sz true with
  | some l => if l.region = .unmapped ∧ l.off = 0 then fail (.accessViolation vaddr sz true)
  | none => fail (.accessViolation vaddr sz true)

/-- `FD_VM_MEM_HADDR_ST`: translate `[vaddr, vaddr+sz)` for writing. -/
def st (vaddr align sz : Nat) : SysM Loc := do
  if sz > longMax then fail .syscall
  let s ← get
  let mem := s.vm.mem.growForWrite s.memCfg (UInt64.ofNat vaddr) sz
  setMem mem
  finishTranslate (mem.translate s.memCfg (UInt64.ofNat vaddr) sz true) vaddr sz align true

/-- `FD_VM_MEM_SLICE_HADDR_LD`: an empty slice needs no mapping. -/
def sliceLd (vaddr align sz : Nat) : SysM (Option Loc) := do
  if sz > longMax then fail .syscall
  if sz = 0 then return none
  return some (← ld vaddr align sz)

/-- `FD_VM_MEM_SLICE_HADDR_ST`. -/
def sliceSt (vaddr align sz : Nat) : SysM (Option Loc) := do
  if sz > longMax then fail .syscall
  if sz = 0 then return none
  return some (← st vaddr align sz)

/-- `FD_VM_MEM_CHECK_NON_OVERLAPPING` on plain addresses. -/
def overlaps (a0 sz0 a1 sz1 : Nat) : Bool :=
  (a0 > a1 && a0 - a1 < sz1) || (a1 ≥ a0 && a1 - a0 < sz0)

structure Query where
  vaddr : Nat
  align : Nat
  sz : Nat
  isSlice : Bool

/-- `FD_VM_TRANSLATE_MUT` (Agave `translate_mut!`): touch every range, then
translate each, then reject overlapping results. -/
def translateMut (qs : List Query) : SysM (List (Option Loc)) := do
  for q in qs do
    if !(q.isSlice && q.sz == 0) then touchSt q.vaddr q.sz
  let mut locs : Array (Option Loc × Nat) := #[]
  for q in qs do
    let l ← if q.isSlice then sliceSt q.vaddr q.align q.sz else some <$> st q.vaddr q.align q.sz
    locs := locs.push (l, q.sz)
  for (li, i) in locs.zipIdx do
    for lj in locs.extract 0 i do
      match li, lj with
      | (some a, sa), (some b, sb) =>
        if a.region = b.region ∧ overlaps a.off sa b.off sb then fail .syscall
      | _, _ => pure ()
  return locs.toList.map (·.1)

def readBytes (l : Loc) (n : Nat) : SysM ByteArray := do
  return ((← getMem).bytes l.region).extract l.off (l.off + n)

/-- Bytes of an optional (possibly empty) slice. -/
def readSlice (l : Option Loc) (n : Nat) : SysM ByteArray :=
  match l with
  | some l => readBytes l n
  | none => pure ByteArray.empty

def writeBytes (l : Loc) (b : ByteArray) : SysM Unit := do
  let m ← getMem
  setMem (m.setBytes l.region (b.copySlice 0 (m.bytes l.region) l.off b.size))

def writeSlice (l : Option Loc) (b : ByteArray) : SysM Unit :=
  match l with
  | some l => writeBytes l b
  | none => pure ()

/-- Little-endian u64 at byte offset `off` of `b`. -/
def u64At (b : ByteArray) (off : Nat) : Nat := loadLE b off 8

/-- A `(vaddr, len)` slice descriptor in VM memory (`SolBytes` / Rust `&[u8]`). -/
structure SliceDesc where
  vaddr : Nat := 0
  len : Nat := 0
  deriving Inhabited

def SliceDesc.size : Nat := 16

open Bincode.Codec in
def SliceDesc.codec : Bincode.Codec SliceDesc := record do
  let vaddr ← field (·.vaddr) u64
  let len ← field (·.len) u64
  return { vaddr, len }

/-- Translate and decode `cnt` 16-byte `(vaddr, len)` slice descriptors at
`vaddr`.  As in Firedancer, the descriptor array is translated before any
bound `maxCnt` on `cnt` is checked. -/
def readSliceDescs (vaddr cnt : Nat) (maxCnt : Option (Nat × SyscallErr) := none) :
    SysM (Array SliceDesc) := do
  let l ← sliceLd vaddr 8 (satMul cnt SliceDesc.size)
  if let some (limit, err) := maxCnt then
    if cnt > limit then fail err
  let raw ← readSlice l (cnt * SliceDesc.size)
  return (Array.range cnt).map fun i =>
    SliceDesc.codec.readAt SliceDesc.size raw (i * SliceDesc.size)

/-- Translate and read the bytes a `SliceDesc` points to. -/
def readDescBytes (d : SliceDesc) : SysM ByteArray := do
  readSlice (← sliceLd d.vaddr 1 d.len) d.len

export Bytes (zeros)

end Sys

/-- A syscall body: the five argument registers r1-r5. -/
abbrev Syscall := Nat → Nat → Nat → Nat → Nat → SysM Unit

end Svm
