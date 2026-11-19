import Svm.Spec.Basic

/-!
# VM memory map

Models: Firedancer `fd_vm_mem_cfg`, `fd_vm_mem_haddr`,
`fd_vm_find_input_mem_region`, `fd_vm_mem_{ld,st}_*`
(`src/flamenco/vm/fd_vm_private.h`).
Agave: `anza-xyz/sbpf` `src/memory_region.rs`.

The virtual address space is five 4 GiB regions:

    0  rodata (sBPF v3+)        3  heap
    1  rodata (sBPF v0-v2)      4  input (one or more sub-regions)
    2  stack

Firedancer zero-initialises stack and heap lazily; that is unobservable, so
here they are simply zero-filled buffers of their full size.

With `virtual_address_space_adjustments` a store past the end of a writable
account region grows the region (`growForWrite`), within the address space
reserved for it and the per-transaction growth limit.  The running growth
total lives in `Memory.resizeDelta` during execution and is synchronised
with the transaction context at syscall boundaries.
-/

namespace Svm

/-- `FD_RUNTIME_ACC_SZ_MAX`: largest account data size (10 MiB). -/
def accSzMax : Nat := 10 * 1024 * 1024

/-- `FD_MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION`. -/
def maxAccountDataGrowthPerTxn : Nat := 2 * accSzMax

/-- `FD_VM_STACK_MAX`: 64 frames of 4096 bytes. -/
def stackMax : Nat := 64 * 4096

def stackRegionStart : U64 := 0x200000000
def inputRegionStart : U64 := 0x400000000

/-- Little-endian load of `n` bytes at `off`. -/
def loadLE (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b.get! off).toNat + 256 * loadLE b (off + 1) n

/-! `loadLE` is compiled to machine words when at most eight bytes are read
(every load the interpreter does).  The definition above stays the
specification; `loadLE_eq_loadLEFast` makes the compiler use `loadLEFast`. -/

/-- `loadLE` in 64-bit arithmetic; exact for `n ≤ 8`. -/
def loadLE64 (b : ByteArray) (off : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => (b.get! off).toUInt64 + 256 * loadLE64 b (off + 1) n

/-- A copy of `loadLE` for the loads `loadLE64` does not cover. -/
def loadLEWide (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b.get! off).toNat + 256 * loadLEWide b (off + 1) n

def loadLEFast (b : ByteArray) (off n : Nat) : Nat :=
  if n ≤ 8 then (loadLE64 b off n).toNat else loadLEWide b off n

theorem loadLE_lt (b : ByteArray) (off n : Nat) : loadLE b off n < 256 ^ n := by
  induction n generalizing off with
  | zero => simp [loadLE]
  | succ n ih =>
    have h := ih (off + 1)
    have hb := (b.get! off).toNat_lt
    simp only [loadLE, Nat.pow_succ]
    omega

theorem loadLE64_toNat (b : ByteArray) (off n : Nat) (hn : n ≤ 8) :
    (loadLE64 b off n).toNat = loadLE b off n := by
  induction n generalizing off with
  | zero => simp [loadLE64, loadLE]
  | succ n ih =>
    have h := ih (off + 1) (by omega)
    have hlt := loadLE_lt b (off + 1) n
    have hb := (b.get! off).toNat_lt
    have hp : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h7 : (256 : Nat) ^ 7 = 72057594037927936 := by decide
    simp only [loadLE64, loadLE, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, h]
    have h256 : (256 : UInt64).toNat = 256 := by decide
    rw [h256]
    omega

theorem loadLEWide_eq (b : ByteArray) (off n : Nat) : loadLEWide b off n = loadLE b off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp [loadLEWide, loadLE, ih]

@[csimp] theorem loadLE_eq_loadLEFast : @loadLE = @loadLEFast := by
  funext b off n
  unfold loadLEFast
  split
  · exact (loadLE64_toNat b off n (by assumption)).symm
  · exact (loadLEWide_eq b off n).symm

/-- Little-endian store of the low `n` bytes of `v` at `off`. -/
def storeLE (b : ByteArray) (off : Nat) (v : Nat) : Nat → ByteArray
  | 0 => b
  | n + 1 => storeLE (b.set! off (UInt8.ofNat (v % 256))) (off + 1) (v / 256) n

/-- `storeLE` of a machine word. -/
def storeLE64 (b : ByteArray) (off : Nat) (v : UInt64) : Nat → ByteArray
  | 0 => b
  | n + 1 => storeLE64 (b.set! off v.toUInt8) (off + 1) (v >>> 8) n

/-- One sub-region of the input region.  Sub-regions are contiguous and
sorted by `vaddrOffset`, starting at 0. -/
structure InputRegion where
  vaddrOffset : Nat
  data : ByteArray
  addressSpaceReserved : Nat
  writable : Bool
  /-- Host address of the region's first byte, up to a multiple of 16.
  Syscalls check pointer alignment on the *host* address, so this residue
  is consensus-relevant. -/
  hostBase : Nat := 0

structure Memory where
  rodata : ByteArray
  stack : ByteArray
  heap : ByteArray
  input : Array InputRegion
  /-- Net account data growth so far in this transaction, in bytes. -/
  resizeDelta : Int := 0

inductive RegionId where
  | unmapped
  | rodata
  | stack
  | heap
  | input (idx : Nat)
  deriving DecidableEq, Repr

/-- A translated address: backing buffer and offset into it. -/
structure Loc where
  region : RegionId
  off : Nat
  deriving DecidableEq, Repr

structure MemCfg where
  /-- sBPF v3+: rodata is mapped at region 0 instead of region 1. -/
  lowerRodata : Bool
  /-- Unmapped 4096-byte gaps between stack frames. -/
  stackGaps : Bool
  /-- Feature `virtual_address_space_adjustments`: account regions grow on
  out-of-bounds writes. -/
  vasAdjust : Bool := false

namespace Memory

/-- A memory without any buffer. -/
def empty : Memory := { rodata := .empty, stack := .empty, heap := .empty, input := #[] }

def bytes (m : Memory) : RegionId → ByteArray
  | .unmapped => ByteArray.empty
  | .rodata => m.rodata
  | .stack => m.stack
  | .heap => m.heap
  | .input i => (m.input[i]?.map (·.data)).getD ByteArray.empty

def setBytes (m : Memory) (r : RegionId) (b : ByteArray) : Memory :=
  match r with
  | .unmapped | .rodata => m
  | .stack => { m with stack := b }
  | .heap => { m with heap := b }
  | .input i => { m with input := m.input.modify i fun x => { x with data := b } }

/-- Copy `b` into region `r` at `off`, written out per region so that the
buffer is updated in place when `m` is not shared (`copyInto_eq`). -/
def copyInto (m : Memory) (r : RegionId) (off : Nat) (b : ByteArray) : Memory :=
  match r with
  | .unmapped | .rodata => m
  | .stack => { m with stack := b.copySlice 0 m.stack off b.size }
  | .heap => { m with heap := b.copySlice 0 m.heap off b.size }
  | .input i => { m with input := m.input.modify i fun x => { x with data := b.copySlice 0 x.data off b.size } }

theorem copyInto_eq (m : Memory) (r : RegionId) (off : Nat) (b : ByteArray) :
    m.copyInto r off b = m.setBytes r (b.copySlice 0 (m.bytes r) off b.size) := by
  cases r with
  | input i =>
    simp only [copyInto, setBytes, bytes]
    congr 1
    apply Array.ext (by simp)
    intro j hj _
    simp only [Array.getElem_modify]
    split
    · next h =>
      subst h
      have hi : i < m.input.size := by simpa using hj
      simp [Array.getElem?_eq_getElem hi]
    · rfl
  | _ => rfl

/-- Firedancer: `fd_vm_get_input_mem_region_idx`.  The first sub-region
whose reserved address range ends after `offset`, else the last one. -/
def inputIdx (m : Memory) (offset : Nat) : Nat :=
  (m.input.findIdx? fun r => offset < r.vaddrOffset + r.addressSpaceReserved).getD
    (m.input.size - 1)

/-- Translate `[vaddr, vaddr+sz)` for a load (`write = false`) or a store.
`none` is an access violation.  As in Firedancer, a zero-size access to an
unmapped region succeeds. -/
def translate (cfg : MemCfg) (m : Memory) (vaddr : U64) (sz : Nat) (write : Bool) :
    Option Loc :=
  let region := (vaddr >>> 32).toNat
  let offset := (vaddr &&& 0xffffffff).toNat
  let flat (rid : RegionId) (size off : Nat) : Option Loc :=
    if sz ≤ size - min off size then some ⟨rid, off⟩ else none
  let rodata : Option Loc := flat .rodata (if write then 0 else m.rodata.size) offset
  let unmapped : Option Loc := flat .unmapped 0 offset
  match region with
  | 0 => if cfg.lowerRodata then rodata else unmapped
  | 1 => if cfg.lowerRodata then unmapped else rodata
  | 2 =>
    if cfg.stackGaps then
      -- An access that starts in a gap frame faults; otherwise the gap
      -- frames below it are squeezed out of the offset.
      if (offset / 0x1000) % 2 = 1 then none
      else flat .stack m.stack.size ((offset / 0x1000) * 0x800 + offset % 0x1000)
    else flat .stack m.stack.size offset
  | 3 => flat .heap m.heap.size offset
  | 4 =>
    let idx := m.inputIdx offset
    match m.input[idx]? with
    | none => none
    | some r =>
      let inRegion := r.data.size - (offset - r.vaddrOffset)
      if sz > inRegion then none
      else if write && !r.writable then none
      else some ⟨.input idx, offset - r.vaddrOffset⟩
  | _ => unmapped

/-- Firedancer `fd_vm_handle_input_mem_region_oob`: before a store, grow
the writable input region it lands in if the store reaches past the
region's current end but stays inside its reserved address space. -/
def growForWrite (cfg : MemCfg) (m : Memory) (vaddr : U64) (sz : Nat) : Memory :=
  if !cfg.vasAdjust || vaddr >>> 32 ≠ 4 then m
  else
    let offset := (vaddr &&& 0xffffffff).toNat
    let idx := m.inputIdx offset
    match m.input[idx]? with
    | none => m
    | some r =>
      let requested := offset + sz - r.vaddrOffset
      if sz ≤ r.data.size - (offset - r.vaddrOffset) then m
      else if !r.writable || requested > r.addressSpaceReserved then m
      else
        let remaining := ((maxAccountDataGrowthPerTxn : Int) - m.resizeDelta).toNat
        let newSz := min (min r.addressSpaceReserved accSzMax) (r.data.size + remaining)
        if newSz ≤ r.data.size then m
        else
          let grown := r.data ++ ByteArray.mk (Array.replicate (newSz - r.data.size) 0)
          { m with
            resizeDelta := m.resizeDelta + ((newSz - r.data.size : Nat) : Int)
            input := m.input.set! idx { r with data := grown } }

/-- Host address of a translated location, up to a multiple of 16. -/
def hostAddr (m : Memory) (l : Loc) : Nat :=
  match l.region with
  | .input i => ((m.input[i]?.map (·.hostBase)).getD 0) + l.off
  | _ => l.off

/-- Zero-extended little-endian load of `n ≤ 8` bytes. -/
def load (m : Memory) (l : Loc) (n : Nat) : U64 :=
  loadLE64 (m.bytes l.region) l.off n

/-- Little-endian store of the low `n` bytes of `v`. -/
def store (m : Memory) (l : Loc) (n : Nat) (v : U64) : Memory :=
  -- Written out per region (it is `m.setBytes r (storeLE (m.bytes r) ..)`)
  -- so that the buffer is updated in place when `m` is not shared.
  match l.region with
  | .unmapped | .rodata => m
  | .stack => { m with stack := storeLE64 m.stack l.off v n }
  | .heap => { m with heap := storeLE64 m.heap l.off v n }
  | .input i =>
    { m with input := m.input.modify i fun x => { x with data := storeLE64 x.data l.off v n } }

end Memory
end Svm
