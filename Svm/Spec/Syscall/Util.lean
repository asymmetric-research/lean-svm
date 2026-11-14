import Svm.Spec.Syscall.Ctx

/-!
# Abort, panic, logging, allocation and memory syscalls

Models: Firedancer `src/flamenco/vm/syscall/fd_vm_syscall_util.c`.
Agave: `syscalls/src/lib.rs`, `syscalls/src/logging.rs`,
`syscalls/src/mem_ops.rs`.

Log text is not modelled (it is not consensus-relevant); the checks that
decide whether a logging syscall succeeds are.
-/

namespace Svm.Sys

/-- `abort`. -/
def abort : Syscall := fun _ _ _ _ _ => throw .syscall

/-- Firedancer `FD_TRANSLATE_STRING`: the bytes must be mapped and valid
UTF-8. -/
def translateString (vaddr sz : Nat) : SysM ByteArray := do
  let l ← sliceLd vaddr 1 sz
  let b ← readSlice l sz
  if !b.validateUTF8 then throw .syscall
  return b

/-- `sol_panic_`. -/
def panic : Syscall := fun fileVaddr fileSz _ _ _ => do
  charge fileSz
  let _ ← translateString fileVaddr fileSz
  throw .syscall

/-- `sol_log_`. -/
def log : Syscall := fun vaddr sz _ _ _ => do
  charge (max sz syscallBaseCost)
  let _ ← translateString vaddr sz
  setR0 0

/-- `sol_log_64_` (`FD_VM_LOG_64_UNITS`). -/
def log64 : Syscall := fun _ _ _ _ _ => do
  charge 100
  setR0 0

/-- `sol_log_compute_units_`. -/
def logComputeUnits : Syscall := fun _ _ _ _ _ => do
  charge syscallBaseCost
  setR0 0

/-- `sol_log_pubkey` (`FD_VM_LOG_PUBKEY_UNITS`). -/
def logPubkey : Syscall := fun vaddr _ _ _ _ => do
  charge 100
  let _ ← ld vaddr 1 32
  setR0 0

/-- `sol_log_data`: a slice of (address, length) pairs. -/
def logData : Syscall := fun sliceVaddr cnt _ _ _ => do
  charge syscallBaseCost
  let l ← sliceLd sliceVaddr 8 (satMul cnt 16)
  let vecs ← readSlice l (cnt * 16)
  charge (satMul syscallBaseCost cnt)
  for i in [0:cnt] do
    charge (u64At vecs (16 * i + 8))
  for i in [0:cnt] do
    let _ ← sliceLd (u64At vecs (16 * i)) 1 (u64At vecs (16 * i + 8))
  setR0 0

/-- `sol_alloc_free_`: a bump allocator over the heap region.  Freeing is a
no-op; an allocation that does not fit returns the null address. -/
def allocFree : Syscall := fun sz freeVaddr _ _ _ => do
  let align := if (← checkAlign) then 8 else 1
  if freeVaddr ≠ 0 then setR0 0
  else
    let s ← get
    let base := Serialize.alignUp s.ctx.heapSz align
    let vaddr := satAdd base 0x300000000
    let newSz := satAdd base sz
    if newSz > s.vm.mem.heap.size then setR0 0
    else
      modifyCtx fun c => { c with heapSz := newSz }
      setR0 vaddr

/-- Firedancer `fd_vm_memmove`: destination is translated (and may grow)
before the source is read. -/
def memmoveCore (dst src sz : Nat) : SysM Unit := do
  if sz = 0 then return
  let [d] ← translateMut [{ vaddr := dst, align := 1, sz, isSlice := true }] | throw .syscall
  let s ← ld src 1 sz
  writeSlice d (← readBytes s sz)

/-- `sol_memmove_`. -/
def memmove : Syscall := fun dst src sz _ _ => do
  chargeMemOp sz
  setR0 0
  memmoveCore dst src sz

/-- `sol_memcpy_`: like `memmove`, but the virtual ranges must not overlap. -/
def memcpy : Syscall := fun dst src sz _ _ => do
  chargeMemOp sz
  setR0 0
  if overlaps src sz dst sz then throw .syscall
  memmoveCore dst src sz

/-- `sol_memcmp_`: writes the difference of the first differing bytes (as
an i32) to `out`. -/
def memcmp : Syscall := fun m0 m1 sz out _ => do
  setR0 0
  chargeMemOp sz
  let l0 ← sliceLd m0 1 sz
  let l1 ← sliceLd m1 1 sz
  let [some o] ← translateMut [{ vaddr := out, align := 4, sz := 4, isSlice := false }]
    | throw .syscall
  let b0 ← readSlice l0 sz
  let b1 ← readSlice l1 sz
  let diff : Int :=
    if l0 = l1 then 0
    else
      match (List.range sz).find? fun i => b0.get! i ≠ b1.get! i with
      | some i => ((b0.get! i).toNat : Int) - ((b1.get! i).toNat : Int)
      | none => 0
  writeBytes o (storeLE (ByteArray.mk (Array.replicate 4 0)) 0 (diff % 2 ^ 32).toNat 4)

/-- `sol_memset_`. -/
def memset : Syscall := fun dst c sz _ _ => do
  setR0 0
  chargeMemOp sz
  if sz = 0 then return
  let [d] ← translateMut [{ vaddr := dst, align := 1, sz, isSlice := true }] | throw .syscall
  writeSlice d (ByteArray.mk (Array.replicate sz (UInt8.ofNat (c % 256))))

end Svm.Sys
