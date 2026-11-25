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

/-- A boolean field. -/
def Serialize.flag (b : Bool) : ByteArray := ByteArray.mk #[if b then 1 else 0]

/-! ## Account records

The serializer writes each instruction account as a record, and the
deserializer reads the record back at the same offsets.  A first reference
starts with the marker `0xff`; a repeated one is only the index of the first
reference (padded to eight bytes in ABI v1). -/

/-! ABI v1 (aligned) record: header, data, growth space and alignment, then
`rent_epoch`. -/
namespace AlignedRecord

open Bytes (u64le zeros)
open Serialize (flag)

/-- The first reference's index and seven bytes of padding. -/
abbrev duplicateSize : Nat := 8
/-- After the marker, `is_signer`, `is_writable`, `executable` and four
bytes of padding. -/
abbrev keyOff : Nat := 1 + 1 + 1 + 1 + 4
abbrev ownerOff : Nat := keyOff + 32
abbrev lamportsOff : Nat := ownerOff + 32
abbrev dataLenOff : Nat := lamportsOff + 8
abbrev dataOff : Nat := dataLenOff + 8
abbrev rentEpochSize : Nat := 8

def header (signer writable executable : Bool) (key owner : Pubkey) (lamports dataLen : Nat) :
    ByteArray :=
  ByteArray.mk #[0xff] ++ flag signer ++ flag writable ++ flag executable ++ zeros 4 ++
    key.bytes ++ owner.bytes ++ u64le lamports ++ u64le dataLen

/-- The header ends where `Deserialize` reads the data. -/
theorem header_size (signer writable executable : Bool) (key owner : Pubkey) (lamports dataLen : Nat) :
    (header signer writable executable key owner lamports dataLen).size = dataOff := by
  simp [header, flag, u64le, Bytes.le, zeros, Bytes.size_mk, Pubkey.size_eq]

end AlignedRecord

/-! ABI v0 (unaligned) record: header, data, then owner, `executable` and
`rent_epoch`. -/
namespace UnalignedRecord

open Bytes (u64le zeros)
open Serialize (flag)

/-- The first reference's index. -/
abbrev duplicateSize : Nat := 1
/-- After the marker, `is_signer` and `is_writable`. -/
abbrev keyOff : Nat := 1 + 1 + 1
abbrev lamportsOff : Nat := keyOff + 32
abbrev dataLenOff : Nat := lamportsOff + 8
abbrev dataOff : Nat := dataLenOff + 8
/-- Owner, `executable` and `rent_epoch` after the data. -/
abbrev trailerSize : Nat := 32 + 1 + 8

def header (signer writable : Bool) (key : Pubkey) (lamports dataLen : Nat) : ByteArray :=
  ByteArray.mk #[0xff] ++ flag signer ++ flag writable ++ key.bytes ++ u64le lamports ++ u64le dataLen

def trailer (owner : Pubkey) (executable : Bool) (rentEpoch : Nat) : ByteArray :=
  owner.bytes ++ flag executable ++ u64le rentEpoch

/-- The header ends where `Deserialize` reads the data. -/
theorem header_size (signer writable : Bool) (key : Pubkey) (lamports dataLen : Nat) :
    (header signer writable key lamports dataLen).size = dataOff := by
  simp [header, flag, u64le, Bytes.le, zeros, Bytes.size_mk, Pubkey.size_eq]

theorem trailer_size (owner : Pubkey) (executable : Bool) (rentEpoch : Nat) :
    (trailer owner executable rentEpoch).size = trailerSize := by
  simp [trailer, flag, u64le, Bytes.le, zeros, Bytes.size_mk, Pubkey.size_eq]

end UnalignedRecord

namespace Serialize

export Bytes (u64le zeros alignUp)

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
    let ia := instr.accounts.getD i default
    match duplicateOf instr.accounts i ia with
    | some first =>
      -- Duplicate: the index of the first occurrence.
      if v0 then s := s.push (ByteArray.mk #[UInt8.ofNat first])
      else s := s.push ((ByteArray.mk #[UInt8.ofNat first]) ++ zeros (AlignedRecord.duplicateSize - 1))
      metas := metas.set! i (metas.getD first default)
    | none =>
      let some acc := t.accounts[ia.indexInTxn]? | throw .notEnoughAccountKeys
      let some k := t.keys[ia.indexInTxn]? | throw .notEnoughAccountKeys
      let canChange := (t.canDataBeChanged instr i).isOk
      let mut m : AccMeta := { originalDataLen := acc.data.size }
      preLens := preLens.set! i acc.data.size
      -- SIMD-0267: both ABIs serialize rent_epoch as u64::MAX,
      -- regardless of the account's historical rent epoch.
      let base := s.vaddr
      if v0 then
        s := s.push (UnalignedRecord.header ia.isSigner ia.isWritable k acc.lamports acc.data.size)
        m := { m with vmKeyAddr := base + UnalignedRecord.keyOff
                      vmLamportsAddr := base + UnalignedRecord.lamportsOff
                      vmDataAddr := base + UnalignedRecord.dataOff }
        let (s', ridx) := writeAccount cfg s i acc.data true canChange
        s := s'
        m := { m with regionIdx := ridx, vmOwnerAddr := s.vaddr }
        s := s.push (UnalignedRecord.trailer acc.owner acc.executable (2 ^ 64 - 1))
      else
        s := s.push (AlignedRecord.header ia.isSigner ia.isWritable acc.executable k acc.owner
          acc.lamports acc.data.size)
        m := { m with vmAddr := base
                      vmKeyAddr := base + AlignedRecord.keyOff
                      vmOwnerAddr := base + AlignedRecord.ownerOff
                      vmLamportsAddr := base + AlignedRecord.lamportsOff
                      vmDataAddr := base + AlignedRecord.dataOff }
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
      s := s.push (u64le (metas.getD i default).vmAddr)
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
