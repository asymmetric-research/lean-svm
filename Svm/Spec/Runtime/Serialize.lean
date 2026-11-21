import Svm.Spec.Runtime.Context
import Svm.Spec.Sbpf.Memory

/-!
# Program input serialization

Models: Firedancer `fd_bpf_loader_input_serialize_parameters`
(`src/flamenco/runtime/program/fd_bpf_loader_serialization.c`).
Agave: `program-runtime/src/serialization.rs`.

The input region holds, per instruction account, its metadata and data,
followed by the instruction data and the program id.  Three layouts exist:

* legacy: one contiguous writable buffer, each account followed by 10 KiB of
  growth space;
* SIMD-0460 (`virtual_address_space_adjustments`): the same bytes, split into one
  metadata region and one data region per account, the latter writable only
  if the program may change the account;
* additionally `account_data_direct_mapping`: account data is not copied;
  its region maps the account itself.

Two ABIs: v1 (aligned, loaders v2/v3/v4) and v0 (unaligned, the deprecated
loader, no growth space).
-/

namespace Svm

/-- `FD_BPF_ALIGN_OF_U128`. -/
def bpfAlignOfU128 : Nat := 8

structure SerializeCfg where
  vasAdjust : Bool
  directMapping : Bool
  directAccountPointers : Bool

/-- Where the pieces of one serialized instruction account live in the VM
address space (Firedancer `fd_vm_acc_region_meta_t`). -/
structure AccMeta where
  originalDataLen : Nat := 0
  vmAddr : Nat := 0
  vmKeyAddr : Nat := 0
  vmOwnerAddr : Nat := 0
  vmLamportsAddr : Nat := 0
  vmDataAddr : Nat := 0
  /-- Index of the account's metadata region (only with `vasAdjust`). -/
  regionIdx : Option Nat := none
  deriving Inhabited

/-- One region of the input address space, described relative to the
serialization buffer. -/
structure RegionDesc where
  /-- Offset of the region's bytes in the buffer; unused when `direct`. -/
  bufOff : Nat
  regionSz : Nat
  addressSpaceReserved : Nat
  writable : Bool
  vaddrOffset : Nat
  /-- The instruction account whose data this region holds, if any. -/
  account : Option Nat
  /-- The region maps the account's data itself, not the buffer. -/
  direct : Bool
  deriving Inhabited

structure Serialized where
  buffer : ByteArray
  regions : Array RegionDesc
  metas : Array AccMeta
  /-- Account data lengths at serialization time, by instruction account. -/
  preLens : Array Nat
  /-- VM address of the instruction data. -/
  instrDataAddr : Nat

namespace Serialize

def u64le (n : Nat) : ByteArray := storeLE (ByteArray.mk (Array.replicate 8 0)) 0 n 8

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

def alignUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- Mutable state of a serialization in progress. -/
structure St where
  buf : ByteArray := ByteArray.empty
  /-- Buffer offset where the region currently being filled starts. -/
  regionStart : Nat := 0
  regions : Array RegionDesc := #[]

namespace St

/-- VM offset just past the last region pushed so far. -/
def regionsEnd (s : St) : Nat :=
  match s.regions.back? with
  | none => 0
  | some r => r.vaddrOffset + r.addressSpaceReserved

/-- VM address of the next byte to be written. -/
def vaddr (s : St) : Nat := inputRegionStart.toNat + s.regionsEnd + (s.buf.size - s.regionStart)

def push (s : St) (b : ByteArray) : St := { s with buf := s.buf ++ b }

/-- Firedancer `new_input_mem_region`. -/
def pushRegion (s : St) (bufOff sz reserved : Nat) (writable : Bool) (account : Option Nat)
    (direct : Bool) : St :=
  let r : RegionDesc :=
    { bufOff := bufOff, regionSz := sz, addressSpaceReserved := reserved, writable := writable,
      vaddrOffset := s.regionsEnd, account := account, direct := direct }
  { s with regions := s.regions.push r }

end St

/-- Firedancer `write_account`: append an account's data (and growth
space) and, with `vasAdjust`, close the metadata region and open the data
region. -/
def writeAccount (cfg : SerializeCfg) (s : St) (i : Nat) (data : ByteArray) (isLoaderV1 : Bool)
    (canChange : Bool) : St × Option Nat :=
  let dlen := data.size
  let alignPad := alignUp dlen bpfAlignOfU128 - dlen
  if !cfg.vasAdjust then
    let s := s.push data
    let s := if isLoaderV1 then s else s.push (zeros (maxPermittedDataIncrease + alignPad))
    (s, none)
  else
    let metaIdx := s.regions.size
    let metaSz := s.buf.size - s.regionStart
    let s := s.pushRegion s.regionStart metaSz metaSz true none false
    let s :=
      if cfg.directMapping then s
      else
        let s := s.push data
        if isLoaderV1 then s else s.push (zeros maxPermittedDataIncrease)
    let reserved := if isLoaderV1 then dlen else dlen + maxPermittedDataIncrease
    let s :=
      if reserved = 0 then s
      else s.pushRegion (s.buf.size - reserved) dlen reserved canChange (some i) cfg.directMapping
    let s := { s with regionStart := s.buf.size }
    let s :=
      if isLoaderV1 then s
      else if !cfg.directMapping then s.push (zeros alignPad)
      else
        let s := s.push (zeros bpfAlignOfU128)
        { s with regionStart := s.regionStart + (bpfAlignOfU128 - alignPad) }
    (s, some metaIdx)

/-- The serializer compares the transaction-account index as a wire byte.
Resolving a fresh account below still uses its full index. -/
def indexByte (a : InstrAccount) : Fin 256 := Fin.ofNat 256 a.indexInTxn

/-- The first earlier instruction position referring to the same index byte.
`none` means this position gets a full account record. -/
def duplicateOf (accounts : Array InstrAccount) (pos : Nat) (a : InstrAccount) : Option Nat :=
  (accounts.toList.take pos).findIdx? fun earlier => indexByte earlier == indexByte a

/-- Write account records and the instruction trailer for either ABI. -/
def writeParameters (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo) (v0 : Bool) (programKey : Pubkey) :
    Except InstrError Serialized := do
  let n := instr.accounts.size
  let mut s : St := {}
  let mut metas : Array AccMeta := Array.replicate n {}
  let mut preLens : Array Nat := Array.replicate n 0
  s := s.push (u64le n)
  for i in [0:n] do
    let ia := instr.accounts[i]!
    match duplicateOf instr.accounts i ia with
    | some first =>
      -- Duplicate: the index of the first occurrence.
      if v0 then s := s.push (ByteArray.mk #[UInt8.ofNat first])
      else s := s.push ((ByteArray.mk #[UInt8.ofNat first]) ++ zeros 7)
      metas := metas.set! i metas[first]!
    | none =>
      let some acc := t.accounts[ia.indexInTxn]? | throw .notEnoughAccountKeys
      let some k := t.keys[ia.indexInTxn]? | throw .notEnoughAccountKeys
      let canChange := (t.canDataBeChanged instr i).isOk
      let mut m : AccMeta := { originalDataLen := acc.data.size }
      preLens := preLens.set! i acc.data.size
      let flag (b : Bool) : ByteArray := ByteArray.mk #[if b then 1 else 0]
      -- SIMD-0267: both ABIs serialize rent_epoch as u64::MAX,
      -- regardless of the account's historical rent epoch.
      if v0 then
        s := s.push (ByteArray.mk #[0xff])
        s := s.push (flag ia.isSigner)
        s := s.push (flag ia.isWritable)
        m := { m with vmKeyAddr := s.vaddr }
        s := s.push k.bytes
        m := { m with vmLamportsAddr := s.vaddr }
        s := s.push (u64le acc.lamports)
        s := s.push (u64le acc.data.size)
        m := { m with vmDataAddr := s.vaddr }
        let (s', ridx) := writeAccount cfg s i acc.data true canChange
        s := s'
        m := { m with regionIdx := ridx, vmOwnerAddr := s.vaddr }
        s := s.push acc.owner.bytes
        s := s.push (flag acc.executable)
        s := s.push (u64le (2 ^ 64 - 1))
      else
        m := { m with vmAddr := s.vaddr }
        s := s.push (ByteArray.mk #[0xff])
        s := s.push (flag ia.isSigner)
        s := s.push (flag ia.isWritable)
        s := s.push (flag acc.executable)
        s := s.push (zeros 4)
        m := { m with vmKeyAddr := s.vaddr }
        s := s.push k.bytes
        m := { m with vmOwnerAddr := s.vaddr }
        s := s.push acc.owner.bytes
        m := { m with vmLamportsAddr := s.vaddr }
        s := s.push (u64le acc.lamports)
        s := s.push (u64le acc.data.size)
        m := { m with vmDataAddr := s.vaddr }
        let (s', ridx) := writeAccount cfg s i acc.data false canChange
        s := s'
        m := { m with regionIdx := ridx }
        s := s.push (u64le (2 ^ 64 - 1))
      metas := metas.set! i m
  s := s.push (u64le instr.data.size)
  let instrDataAddr := s.vaddr
  s := s.push instr.data
  s := s.push programKey.bytes
  -- SIMD-0449: ABIv1 alone appends a pointer for each account position,
  -- including duplicates, after the program ID.
  if !v0 && cfg.directAccountPointers then
    let cur := s.vaddr
    s := s.push (zeros (alignUp cur bpfAlignOfU128 - cur))
    for i in [0:n] do
      s := s.push (u64le metas[i]!.vmAddr)
  let lastSz := s.buf.size - s.regionStart
  s := s.pushRegion s.regionStart lastSz lastSz true none false
  return { buffer := s.buf, regions := s.regions, metas, preLens, instrDataAddr }

/-- Check the instruction before writing its ABI image. -/
def run (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo) (v0 : Bool) :
    Except InstrError Serialized := do
  if instr.accounts.size > maxInstrAccounts then throw .maxAccountsExceeded
  let some programKey := t.programKey? instr | throw .unsupportedProgramId
  writeParameters cfg t instr v0 programKey

end Serialize

/-- Serialize the instruction's accounts and data into the VM input
region.  `isDeprecated`: the program is owned by the deprecated loader. -/
def serializeParameters (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo)
    (isDeprecated : Bool) : Except InstrError Serialized :=
  Serialize.run cfg t instr isDeprecated

/-- The input memory regions a serialization gives rise to.  Without
`vasAdjust` Firedancer's region list is the same single region. -/
def Serialized.inputRegions (sr : Serialized) (t : TxnCtx) (instr : InstrInfo) :
    Array InputRegion :=
  sr.regions.map fun r =>
    let data :=
      if r.direct then
        match r.account.bind (t.instrAccount? instr) with
        | some acc => acc.data
        | none => ByteArray.empty
      else sr.buffer.extract r.bufOff (r.bufOff + r.regionSz)
    -- The serialization buffer is page aligned; directly mapped account
    -- data is 8-aligned (Firedancer `FD_ACCOUNT_REC_ALIGN`).
    { vaddrOffset := r.vaddrOffset, data, addressSpaceReserved := r.addressSpaceReserved,
      writable := r.writable, hostBase := if r.direct then 0 else r.bufOff }

end Svm
