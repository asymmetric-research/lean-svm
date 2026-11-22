import Svm.Spec.Bytes
import Svm.Spec.Loader.ElfConstants
import Svm.Spec.Sbpf.Murmur3
import Svm.Spec.Sbpf.Version
import Svm.Spec.Syscall.Registry
import Svm.Spec.Codec

/-!
# sBPF ELF loader

Models: Firedancer `fd_sbpf_elf_peek` / `fd_sbpf_program_load`
(`src/ballet/sbpf/fd_sbpf_loader.c`).
Agave: `anza-xyz/sbpf` `src/elf.rs`, `src/elf_parser/mod.rs`.

Two loaders exist:

* **lenient** (sBPF v0-v2): parse the ELF, validate it, copy the file,
  rewrite every relative `call` immediate to the hash of its target, apply
  the dynamic relocations, then assemble the read-only image from the
  `.text`, `.rodata`, `.data.rel.ro` and `.eh_frame` sections placed at
  their section addresses;
* **strict** (sBPF v3+, SIMD-0189): exactly a read-only segment and a
  bytecode segment at fixed addresses, no relocations.

Integers in ELF headers are unsigned 64-bit in the reference
implementation.  Where Firedancer relies on wrap-around or saturation, this
model says so explicitly (`% 2 ^ 64`, `satAdd`).  The order of checks and
the error returned are those of Firedancer, so error codes can be compared
against fixtures, though only success vs. failure is consensus-relevant.
-/

namespace Svm.Elf

/-- `FD_SBPF_ELF_PARSER_ERR_*` (Agave `ElfParserError`). -/
inductive ParseError where
  | invalidFileHeader | invalidProgramHeader | invalidSectionHeader | invalidString
  | stringTooLong | outOfBounds | invalidSize | overlap | sectionNotInOrder
  | noSectionNameStringTable | invalidDynamicSectionTable | invalidRelocationTable
  | invalidAlignment | noStringTable | noDynamicStringTable
  deriving DecidableEq, Repr

/-- `FD_SBPF_ELF_ERR_*` (Agave `ElfError`). -/
inductive ElfError where
  | failedToParse | entrypointOutOfBounds | invalidEntrypoint | failedToGetSection
  | unresolvedSymbol | sectionNotFound | relativeJumpOutOfBounds | symbolHashCollision
  | wrongEndianness | wrongAbi | wrongMachine | wrongClass | notOneTextSection
  | writableSectionNotSupported | addressOutsideLoadableSection | invalidVirtualAddress
  | unknownRelocation | failedToReadRelocationInfo | wrongType | unknownSymbol
  | valueOutOfBounds | unsupportedSbpfVersion | invalidProgramHeader
  deriving DecidableEq, Repr

/-- Firedancer's (negated) error number. -/
def ElfError.code : ElfError → Nat
  | .failedToParse => 1 | .entrypointOutOfBounds => 2 | .invalidEntrypoint => 3
  | .failedToGetSection => 4 | .unresolvedSymbol => 5 | .sectionNotFound => 6
  | .relativeJumpOutOfBounds => 7 | .symbolHashCollision => 8 | .wrongEndianness => 9
  | .wrongAbi => 10 | .wrongMachine => 11 | .wrongClass => 12 | .notOneTextSection => 13
  | .writableSectionNotSupported => 14 | .addressOutsideLoadableSection => 15
  | .invalidVirtualAddress => 16 | .unknownRelocation => 17
  | .failedToReadRelocationInfo => 18 | .wrongType => 19 | .unknownSymbol => 20
  | .valueOutOfBounds => 21 | .unsupportedSbpfVersion => 22 | .invalidProgramHeader => 23

/-- Firedancer `fd_sbpf_elf_parser_err_to_elf_err`. -/
def ParseError.toElf : ParseError → ElfError
  | .outOfBounds => .valueOutOfBounds
  | .invalidProgramHeader => .invalidProgramHeader
  | _ => .failedToParse

/-! ## Byte-level access -/

export Bytes (u64Max satAdd satMul)

/-- Byte at `i`, zero past the end. -/
def byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- Little-endian unsigned integer; out-of-range bytes read as zero (the
loader only reads after bounds checks). -/
def rd (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (byteAt b off).toNat + 256 * rd b (off + 1) n

theorem rd_lt (b : ByteArray) (off n : Nat) : rd b off n < 256 ^ n := by
  induction n generalizing off with
  | zero => simp [rd]
  | succ n ih =>
    have h := ih (off + 1)
    have hb := (byteAt b off).toNat_lt
    simp only [rd, Nat.pow_succ]
    omega

def ehdrSz : Nat := 64
def phdrSz : Nat := 56
def shdrSz : Nat := 64
def symSz : Nat := 24
def relSz : Nat := 16
def dynSz : Nat := 16

def mmBytecode : Nat := 0x100000000
def mmStack : Nat := 0x200000000

/-- `Elf64_Ehdr`, starting with the identification bytes. -/
structure Ehdr where
  magic : Nat
  elfClass : Nat
  dataEncoding : Nat
  identVersion : Nat
  osabi : Nat
  /-- `EI_ABIVERSION` and the padding of the identification bytes. -/
  identPad : Nat
  type : Nat
  machine : Nat
  version : Nat
  entry : Nat
  phoff : Nat
  shoff : Nat
  flags : Nat
  ehsize : Nat
  phentsize : Nat
  phnum : Nat
  shentsize : Nat
  shnum : Nat
  shstrndx : Nat
  deriving Inhabited

open Bincode Codec in
def Ehdr.codec : Codec Ehdr := record do
  let magic ← field (·.magic) u32
  let elfClass ← field (·.elfClass) u8
  let dataEncoding ← field (·.dataEncoding) u8
  let identVersion ← field (·.identVersion) u8
  let osabi ← field (·.osabi) u8
  let identPad ← field (·.identPad) u64
  let type ← field (·.type) u16
  let machine ← field (·.machine) u16
  let version ← field (·.version) u32
  let entry ← field (·.entry) u64
  let phoff ← field (·.phoff) u64
  let shoff ← field (·.shoff) u64
  let flags ← field (·.flags) u32
  let ehsize ← field (·.ehsize) u16
  let phentsize ← field (·.phentsize) u16
  let phnum ← field (·.phnum) u16
  let shentsize ← field (·.shentsize) u16
  let shnum ← field (·.shnum) u16
  let shstrndx ← field (·.shstrndx) u16
  return { magic, elfClass, dataEncoding, identVersion, osabi, identPad, type, machine, version, entry,
           phoff, shoff, flags, ehsize, phentsize, phnum, shentsize, shnum, shstrndx }

def Ehdr.read (b : ByteArray) : Ehdr := Ehdr.codec.readAt ehdrSz b 0

def Ehdr.phEnd (e : Ehdr) : Nat := e.phoff + e.phnum * phdrSz
def Ehdr.shEnd (e : Ehdr) : Nat := e.shoff + e.shnum * shdrSz

/-- `Elf64_Phdr`, without the alignment. -/
structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  paddr : Nat
  filesz : Nat
  memsz : Nat
  deriving Inhabited

open Bincode Codec in
def Phdr.codec : Codec Phdr := record do
  let type ← field (·.type) u32
  let flags ← field (·.flags) u32
  let offset ← field (·.offset) u64
  let vaddr ← field (·.vaddr) u64
  let paddr ← field (·.paddr) u64
  let filesz ← field (·.filesz) u64
  let memsz ← field (·.memsz) u64
  field (fun _ => ()) (skip 8)  -- `p_align`
  return { type, flags, offset, vaddr, paddr, filesz, memsz }

def Phdr.read (b : ByteArray) (off : Nat) : Phdr := Phdr.codec.readAt phdrSz b off

/-- `Elf64_Shdr`, without the link, info, alignment and entry size. -/
structure Shdr where
  name : Nat
  type : Nat
  flags : Nat
  addr : Nat
  offset : Nat
  size : Nat
  deriving Inhabited

open Bincode Codec in
def Shdr.codec : Codec Shdr := record do
  let name ← field (·.name) u32
  let type ← field (·.type) u32
  let flags ← field (·.flags) u64
  let addr ← field (·.addr) u64
  let offset ← field (·.offset) u64
  let size ← field (·.size) u64
  field (fun _ => ()) (skip 24)  -- `sh_link`, `sh_info`, `sh_addralign`, `sh_entsize`
  return { name, type, flags, addr, offset, size }

def Shdr.read (b : ByteArray) (off : Nat) : Shdr := Shdr.codec.readAt shdrSz b off

def Shdr.nobits (s : Shdr) : Bool := s.type == shtNobits

def Shdr.writableAlloc (s : Shdr) : Bool :=
  let mask := shfWrite ||| shfAlloc
  (s.flags &&& mask) == mask

/-- Firedancer `fd_shdr_get_file_range`: `(0, 0)` for `SHT_NOBITS`. -/
def Shdr.fileRange (s : Shdr) : Nat × Nat :=
  if s.nobits then (0, 0) else (s.offset, satAdd s.offset s.size)

/-- `Elf64_Sym`, without the visibility, the section index and the size. -/
structure Sym where
  name : Nat
  info : Nat
  value : Nat
  deriving Inhabited

open Bincode Codec in
def Sym.codec : Codec Sym := record do
  let name ← field (·.name) u32
  let info ← field (·.info) u8
  field (fun _ => ()) (skip 3)  -- `st_other`, `st_shndx`
  let value ← field (·.value) u64
  field (fun _ => ()) (skip 8)  -- `st_size`
  return { name, info, value }

def Sym.read (b : ByteArray) (off : Nat) : Sym := Sym.codec.readAt symSz b off

/-- `ELF64_ST_TYPE`: the low nibble is the type, the high nibble the binding. -/
def Sym.isFunction (s : Sym) : Bool := (s.info &&& 0xf) == sttFunc

/-- `Elf64_Rel`. -/
structure Rel where
  offset : Nat
  info : Nat
  deriving Inhabited

open Bincode Codec in
def Rel.codec : Codec Rel := record do
  let offset ← field (·.offset) u64
  let info ← field (·.info) u64
  return { offset, info }

def Rel.read (b : ByteArray) (off : Nat) : Rel := Rel.codec.readAt relSz b off

/-- `Elf64_Dyn`. -/
structure Dyn where
  tag : Nat
  value : Nat
  deriving Inhabited

open Bincode Codec in
def Dyn.codec : Codec Dyn := record do
  let tag ← field (·.tag) u64
  let value ← field (·.value) u64
  return { tag, value }

def Dyn.read (b : ByteArray) (off : Nat) : Dyn := Dyn.codec.readAt dynSz b off

def nthShdr (b : ByteArray) (e : Ehdr) (i : Nat) : Shdr := Shdr.read b (e.shoff + i * shdrSz)
def nthPhdr (b : ByteArray) (e : Ehdr) (i : Nat) : Phdr := Phdr.read b (e.phoff + i * phdrSz)

/-- `!(a_end <= b_start || b_end <= a_start)`. -/
def overlap (aS aE bS bE : Nat) : Bool := !(aE ≤ bS || bE ≤ aS)

/-- Firedancer `fd_sbpf_lenient_get_string_in_section`: the NUL-terminated
string at `offInSec` of a string table, at most `maxLen` bytes including
the terminator. -/
def getString (b : ByteArray) (sec : Shdr) (offInSec maxLen : Nat) :
    Except ParseError ByteArray := do
  if sec.type ≠ shtStrtab then throw .invalidSectionHeader
  let start := sec.offset + offInSec
  if start > u64Max then throw .outOfBounds
  let stop := min ((sec.offset + sec.size) % 2 ^ 64) ((start + maxLen) % 2 ^ 64)
  if stop > b.size then throw .outOfBounds
  if stop < start then throw .outOfBounds
  match (List.range (stop - start)).find? (fun i => byteAt b (start + i) == 0) with
  | none => throw .stringTooLong
  | some n => return b.extract start (start + n)

def bytesEq (s : ByteArray) (lit : String) : Bool := s == lit.toUTF8
def startsWith (s : ByteArray) (lit : String) : Bool :=
  let l := lit.toUTF8
  s.size ≥ l.size && s.extract 0 l.size == l

/-! ## Configuration and results -/

structure Config where
  /-- `reject_broken_elfs` / `elf_deploy_checks`: stricter checks applied
  when a program is deployed. -/
  rejectBroken : Bool
  minVersion : Nat
  maxVersion : Nat
  /-- Registered syscall keys. -/
  isSyscall : UInt32 → Bool

/-- A loaded program. -/
structure Loaded where
  version : SbpfVersion
  /-- The read-only image.  Lenient: all read-only sections at their
  addresses (it contains the text).  Strict: the read-only segment followed
  by the bytecode segment. -/
  image : ByteArray
  /-- Size of the read-only region the VM maps (Firedancer
  `prog->rodata_sz`). -/
  rodataSz : Nat
  /-- Byte offset of the text in `image`. -/
  textAt : Nat
  /-- `info.text_off` as reported by Firedancer (lenient: the text
  section's address truncated to 32 bits). -/
  textOff : Nat
  textCnt : Nat
  /-- Size of the text in bytes (Firedancer `info.text_sz`); not necessarily
  a multiple of 8 for the lenient loader. -/
  textSz : Nat
  entryPc : Nat
  /-- Registered internal call targets (lenient only), without the entry. -/
  calldests : List Nat

/-- Firedancer `fd_sbpf_program_get_sbpf_version_or_err`: the version is
the ELF header's `e_flags`. -/
def readVersion (cfg : Config) (b : ByteArray) : Except ElfError Nat := do
  if b.size < 52 then throw .valueOutOfBounds
  let flags := (Ehdr.read b).flags
  let v := if flags < 5 then flags else 5
  if !(cfg.minVersion ≤ v ∧ v ≤ cfg.maxVersion) then throw .unsupportedSbpfVersion
  return v

/-! ## Strict loader (sBPF v3+) -/

structure StrictInfo where
  rodataSz : Nat
  textSz : Nat
  phdr0 : Phdr
  bytecode : Phdr

/-- SIMD-0189 strict headers. The document permits `p_offset ≤ file.len()`;
Firedancer `fd_sbpf_elf_peek_strict` and `solana-sbpf`'s strict ELF parser
require `p_offset < file.len()`, even for a zero-length segment. -/
def peekStrict (b : ByteArray) : Except ParseError StrictInfo := do
  let sz := b.size
  if sz < ehdrSz then throw .outOfBounds
  let e := Ehdr.read b
  let phEnd := satAdd ehdrSz (satMul e.phnum phdrSz)
  let hdrErr :=
    e.magic ≠ elfMagic || e.elfClass ≠ elfClass64 || e.dataEncoding ≠ elfDataLsb || e.identVersion ≠ evCurrent
    || e.osabi ≠ osabiNone || e.identPad ≠ 0 || e.machine ≠ emBpf || e.version ≠ evCurrent || e.phoff ≠ ehdrSz
    || e.ehsize ≠ ehdrSz || e.phentsize ≠ phdrSz || e.phnum == 0 || phEnd > sz
  if hdrErr then throw .invalidFileHeader
  let expVaddr : Nat → Nat := fun i => if i = 0 then 0 else mmBytecode
  let expFlags : Nat → Nat := fun i => if i = 0 then pfRead else pfExec
  let phdr0 := Phdr.read b ehdrSz
  let skip := phdr0.flags ≠ expFlags 0
  if !skip && e.phnum < 2 then throw .invalidFileHeader
  let mut expected := phEnd
  let mut bytecode : Phdr := { type := 0, flags := 0, offset := 0, vaddr := 0, paddr := 0,
                               filesz := 0, memsz := 0 }
  let phCount := min e.phnum 2
  -- At most two program headers are checked: (rodata, bytecode), or just
  -- the bytecode one when the first header is not read-only.
  for pi in [0:phCount] do
    let ei := pi + (if skip then 1 else 0)
    if ei ≥ 2 then break
    let ph := Phdr.read b (ehdrSz + pi * phdrSz)
    let err :=
      ph.type ≠ ptLoad || ph.flags ≠ expFlags ei || ph.offset ≠ expected || ph.offset ≥ sz
      || ph.offset % 8 ≠ 0 || ph.vaddr ≠ expVaddr ei || ph.paddr ≠ expVaddr ei
      || ph.filesz ≠ ph.memsz || ph.filesz > sz - ph.offset || ph.filesz % 8 ≠ 0
      || ph.memsz ≥ 0x100000000
    if err then throw .invalidProgramHeader
    expected := satAdd expected ph.filesz
    if ei == 1 then bytecode := ph
  if skip then bytecode := phdr0
  let entryChk := (e.entry + 7) % 2 ^ 64
  if !(bytecode.vaddr ≤ entryChk ∧ entryChk < bytecode.vaddr + bytecode.memsz)
      || e.entry % 8 ≠ 0 then
    throw .invalidFileHeader
  return { rodataSz := if skip then 0 else phdr0.memsz, textSz := bytecode.memsz, phdr0, bytecode }

/-- Firedancer `fd_sbpf_program_load_strict`. -/
def loadStrict (v : SbpfVersion) (b : ByteArray) (si : StrictInfo) : Loaded :=
  let e := Ehdr.read b
  let image := b.extract si.phdr0.offset (si.phdr0.offset + si.rodataSz + si.textSz)
  { version := v, image, rodataSz := si.rodataSz, textAt := si.rodataSz, textOff := 0
    textCnt := si.textSz / 8, textSz := si.textSz, entryPc := (e.entry - si.bytecode.vaddr) / 8, calldests := [] }

/-! ## Lenient loader (sBPF v0-v2) -/

structure LInfo where
  phndxDyn : Option Nat := none
  shndxDyn : Option Nat := none
  shndxSymtab : Option Nat := none
  shndxStrtab : Option Nat := none
  shndxDynstr : Option Nat := none
  shndxDynsymtab : Option Nat := none
  dtRelOff : Nat := 0
  dtRelSz : Nat := 0

namespace Lenient

def readHeader (b : ByteArray) : Except ParseError Ehdr := do
  if b.size < ehdrSz then throw .outOfBounds
  let e := Ehdr.read b
  if e.magic ≠ elfMagic || e.elfClass ≠ elfClass64 || e.dataEncoding ≠ elfDataLsb
      || e.identVersion ≠ evCurrent || e.version ≠ evCurrent
      || e.ehsize ≠ ehdrSz || e.phentsize ≠ phdrSz || e.shentsize ≠ shdrSz
      || e.shstrndx ≥ e.shnum then
    throw .invalidFileHeader
  return e

/-- Validate both table extents and the null section before scanning any segment. -/
def checkHeaderTables (b : ByteArray) (e : Ehdr) : Except ParseError Unit := do
  if e.phEnd > u64Max then throw .outOfBounds
  if overlap 0 ehdrSz e.phoff e.phEnd then throw .overlap
  if e.phEnd > b.size then throw .outOfBounds
  if e.phoff % 8 ≠ 0 then throw .invalidAlignment
  if e.shEnd > u64Max then throw .outOfBounds
  if overlap 0 ehdrSz e.shoff e.shEnd then throw .overlap
  if overlap e.phoff e.phEnd e.shoff e.shEnd then throw .overlap
  if e.shEnd > b.size then throw .outOfBounds
  if e.shoff % 8 ≠ 0 then throw .invalidAlignment
  if (nthShdr b e 0).type ≠ shtNull then throw .invalidSectionHeader

/-- Check every loadable segment in address order and remember the first `PT_DYNAMIC`. -/
def parseProgramHeaders (b : ByteArray) (e : Ehdr) : Except ParseError (Option Nat) := do
  let mut dynamicIdx := none
  let mut previousAddr := 0
  for i in [0:e.phnum] do
    let ph := nthPhdr b e i
    if ph.type ≠ ptLoad then
      if ph.type == ptDynamic && dynamicIdx.isNone then dynamicIdx := some i
      continue
    if ph.vaddr < previousAddr then throw .invalidProgramHeader
    if ph.offset + ph.filesz > u64Max then throw .outOfBounds
    if ph.offset + ph.filesz > b.size then throw .outOfBounds
    previousAddr := ph.vaddr
  return dynamicIdx

/-- Check file-backed sections in file order and remember the first `SHT_DYNAMIC`. -/
def parseSectionHeaders (b : ByteArray) (e : Ehdr) : Except ParseError (Option Nat) := do
  let phEnd := e.phEnd
  let shEnd := e.shEnd
  let mut dynamicIdx := none
  let mut previousEnd := 0
  for i in [0:e.shnum] do
    let sh := nthShdr b e i
    if sh.nobits then continue
    if sh.type == shtDynamic && dynamicIdx.isNone then dynamicIdx := some i
    let start := sh.offset
    let stop := start + sh.size
    if stop > u64Max then throw .outOfBounds
    if overlap start stop 0 ehdrSz then throw .overlap
    if overlap start stop e.phoff phEnd then throw .overlap
    if overlap start stop e.shoff shEnd then throw .overlap
    if start < previousEnd then throw .sectionNotInOrder
    if stop > b.size then throw .outOfBounds
    previousEnd := stop
  return dynamicIdx

/-- Resolve section names after all section ranges have passed their checks. -/
def indexNamedSections (b : ByteArray) (e : Ehdr) (info : LInfo) : Except ParseError LInfo := do
  let mut info := info
  if e.shstrndx == 0 then throw .noSectionNameStringTable
  let names := nthShdr b e e.shstrndx
  if names.type ≠ shtStrtab then throw .invalidSectionHeader
  for i in [0:e.shnum] do
    let name ← getString b names (nthShdr b e i).name 16
    if bytesEq name ".symtab" then
      if info.shndxSymtab.isSome then throw .invalidSectionHeader
      info := { info with shndxSymtab := some i }
    else if bytesEq name ".strtab" then
      if info.shndxStrtab.isSome then throw .invalidSectionHeader
      info := { info with shndxStrtab := some i }
    else if bytesEq name ".dynstr" then
      if info.shndxDynstr.isSome then throw .invalidSectionHeader
      info := { info with shndxDynstr := some i }
  return info

/-- A usable `PT_DYNAMIC` (even an empty one) wins. An unusable segment
falls back to `SHT_DYNAMIC`; an unusable fallback section is an error. -/
def dynamicTableRange (b : ByteArray) (e : Ehdr) (info : LInfo) : Except ParseError (Option (Nat × Nat)) := do
  if let some pi := info.phndxDyn then
    let ph := nthPhdr b e pi
    let start := ph.offset
    let stop := (ph.offset + ph.filesz) % 2 ^ 64
    if start ≤ stop && stop ≤ b.size && ph.filesz % dynSz == 0 && start % 8 == 0 then
      return some (start, stop)
  let some si := info.shndxDyn | return none
  let sh := nthShdr b e si
  let stop := sh.offset + sh.size
  if stop > u64Max || sh.size % dynSz ≠ 0 || stop > b.size || sh.offset % 8 ≠ 0 then
    throw .invalidDynamicSectionTable
  return some (sh.offset, stop)

structure DynamicTags where
  relAddr : Nat := 0
  relSize : Nat := 0
  relEntrySize : Nat := 0
  symtabAddr : Nat := 0

/-- Only these four tags affect loading. The last value before `DT_NULL` wins. -/
def readDynamicTags (b : ByteArray) (start stop : Nat) : DynamicTags := Id.run do
  let mut tags : DynamicTags := {}
  for i in [0:(stop - start) / dynSz] do
    let d := Dyn.read b (start + i * dynSz)
    match d.tag with
    | Elf.dtNull => break
    | Elf.dtRel => tags := { tags with relAddr := d.value }
    | Elf.dtRelSz => tags := { tags with relSize := d.value }
    | Elf.dtRelEnt => tags := { tags with relEntrySize := d.value }
    | Elf.dtSymtab => tags := { tags with symtabAddr := d.value }
    | _ => continue
  return tags

/-- `DT_REL` uses the first segment containing the address, regardless of
segment type. Without one, a section must start at that exact address. -/
def relocationOffset (b : ByteArray) (e : Ehdr) (addr : Nat) : Except ParseError Nat := do
  for i in [0:e.phnum] do
    let ph := nthPhdr b e i
    if ph.vaddr + ph.memsz > u64Max then throw .outOfBounds
    if ph.vaddr ≤ addr && addr < ph.vaddr + ph.memsz then
      let off := addr - ph.vaddr + ph.offset
      if off > u64Max then throw .outOfBounds
      return off
  let some i := (List.range e.shnum).find? (fun i => (nthShdr b e i).addr == addr)
    | throw .invalidDynamicSectionTable
  return (nthShdr b e i).offset

def parseRelocationTable (b : ByteArray) (e : Ehdr) (tags : DynamicTags) (info : LInfo) :
    Except ParseError LInfo := do
  if tags.relAddr == 0 then return info
  if tags.relEntrySize ≠ relSz || tags.relSize == 0 then throw .invalidDynamicSectionTable
  let off ← relocationOffset b e tags.relAddr
  let size := tags.relSize
  if off + size > u64Max then throw .outOfBounds
  if size % relSz ≠ 0 || off + size > b.size || off % 8 ≠ 0 then throw .invalidDynamicSectionTable
  return { info with dtRelOff := off % 2 ^ 32, dtRelSz := size % 2 ^ 32 }

def parseDynamicSymtab (b : ByteArray) (e : Ehdr) (addr : Nat) (info : LInfo) : Except ParseError LInfo := do
  if addr == 0 then return info
  let some i := (List.range e.shnum).find? (fun i => (nthShdr b e i).addr == addr)
    | throw .invalidDynamicSectionTable
  let sh := nthShdr b e i
  if sh.type ≠ shtSymtab && sh.type ≠ shtDynsym then throw .invalidSectionHeader
  if sh.offset + sh.size > u64Max then throw .outOfBounds
  if sh.size % symSz ≠ 0 then throw .invalidSize
  if sh.offset + sh.size > b.size then throw .outOfBounds
  if sh.offset % 8 ≠ 0 then throw .invalidAlignment
  return { info with shndxDynsymtab := some i }

end Lenient

/-- Firedancer `fd_sbpf_lenient_elf_parse` (Agave `Elf64::parse`), in rejection order. -/
def lenientParse (b : ByteArray) : Except ParseError LInfo := do
  let e ← Lenient.readHeader b
  Lenient.checkHeaderTables b e
  let phndxDyn ← Lenient.parseProgramHeaders b e
  let shndxDyn ← Lenient.parseSectionHeaders b e
  let info ← Lenient.indexNamedSections b e { phndxDyn, shndxDyn }
  let some (start, stop) ← Lenient.dynamicTableRange b e info | return info
  let tags := Lenient.readDynamicTags b start stop
  let info ← Lenient.parseRelocationTable b e tags info
  Lenient.parseDynamicSymtab b e tags.symtabAddr info

structure VInfo where
  text : Shdr
  textOff : Nat
  textSz : Nat
  textCnt : Nat
  calldestsMax : Nat

/-- Firedancer `fd_sbpf_lenient_elf_validate` (Agave `Executable::validate`). -/
def lenientValidate (b : ByteArray) : Except ElfError VInfo := do
  let e := Ehdr.read b
  if e.elfClass ≠ elfClass64 then throw .wrongClass
  if e.dataEncoding ≠ elfDataLsb then throw .wrongEndianness
  if e.osabi ≠ osabiNone then throw .wrongAbi
  if e.machine ≠ emBpf && e.machine ≠ emSbpf then throw .wrongMachine
  if e.type ≠ etDyn then throw .wrongType
  let names := nthShdr b e e.shstrndx
  let mut text : Option Shdr := none
  let mut writableErr := false
  let mut oobErr := false
  for i in [0:e.shnum] do
    let sh := nthShdr b e i
    let name ← match getString b names sh.name 16 with
      | .ok n => pure n
      | .error pe => throw pe.toElf
    if bytesEq name ".text" then
      if text.isNone then text := some sh else throw .notOneTextSection
    if startsWith name ".bss" ||
        (sh.writableAlloc && startsWith name ".data" && !startsWith name ".data.rel") then
      writableErr := true
    if sh.offset + sh.size > u64Max || sh.offset + sh.size > b.size then oobErr := true
  let some ts := text | throw .notOneTextSection
  if writableErr then throw .writableSectionNotSupported
  if oobErr then throw .valueOutOfBounds
  if !(ts.addr ≤ e.entry ∧ e.entry < satAdd ts.addr ts.size) then throw .entrypointOutOfBounds
  let (lo, hi) := ts.fileRange
  return { text := ts, textOff := ts.addr % 2 ^ 32, textSz := hi - lo
           textCnt := ((hi - lo) / 8) % 2 ^ 32, calldestsMax := (min ts.size b.size + 7) / 8 }

/-- `FD_SBPF_ENTRYPOINT_PC`: the pc whose key is the key of "entrypoint". -/
def entrypointPc : Nat := 0xb00c380

/-- Key of "entrypoint" (`FD_SBPF_ENTRYPOINT_HASH`). -/
def entrypointKey : UInt32 := 0x71e3cf81

/-- Loading state: the relocated copy of the file and the function
registry. -/
structure LoadSt where
  img : ByteArray
  entryPc : Option Nat := none
  calldests : List Nat := []

/-- Firedancer `fd_sbpf_register_function_hashed_legacy` (Agave
`FunctionRegistry::register_function_hashed_legacy`).  Returns the key the
call instruction will carry. -/
def register (cfg : Config) (calldestsMax : Nat) (st : LoadSt) (namedEntry : Bool)
    (target : Nat) : Except ElfError (LoadSt × UInt32) := do
  let isEntry := namedEntry || target == entrypointPc
  let mut st := st
  let key ←
    if isEntry then do
      if let some e := st.entryPc then
        if e ≠ target then throw .symbolHashCollision
      st := { st with entryPc := some target }
      pure entrypointKey
    else pure (pchash (target % 2 ^ 32))
  if cfg.isSyscall key then throw .symbolHashCollision
  if !isEntry && calldestsMax > 0 && target < calldestsMax && !st.calldests.contains target then
    st := { st with calldests := target :: st.calldests }
  return (st, key)

def write32 (img : ByteArray) (off v : Nat) : ByteArray := storeLE img off (v % 2 ^ 32) 4

/-- The dynamic symbol a relocation refers to. -/
def relSymbol (b : ByteArray) (e : Ehdr) (li : LInfo) (rInfo : Nat) : Except ElfError Sym := do
  let some ds := li.shndxDynsymtab | throw .unknownSymbol
  let sh := nthShdr b e ds
  let rSym := rInfo / 2 ^ 32
  if rSym ≥ sh.size / symSz then throw .unknownSymbol
  return Sym.read b (sh.offset + rSym * symSz)

/-- `R_BPF_64_64`: absolute symbol address into an `lddw` immediate pair. -/
def relocAbs (b : ByteArray) (e : Ehdr) (li : LInfo) (st : LoadSt) (rOffset rInfo : Nat) :
    Except ElfError LoadSt := do
  let sz := b.size
  let immOff := satAdd rOffset 4
  if satAdd immOff 4 > sz then throw .valueOutOfBounds
  let sym ← relSymbol b e li rInfo
  let addr := satAdd sym.value (rd st.img immOff 4)
  let addr := if addr < mmBytecode then satAdd addr mmBytecode else addr
  if satAdd immOff 4 > sz then throw .valueOutOfBounds
  let img := write32 st.img immOff addr
  let hiOff := satAdd immOff 8
  if satAdd hiOff 4 > sz then throw .valueOutOfBounds
  return { st with img := write32 img hiOff (addr / 2 ^ 32) }

/-- `R_BPF_64_RELATIVE`: rebase an address to the program region; an `lddw`
pair inside the text, a 64-bit word elsewhere. -/
def relocRelative (b : ByteArray) (text : Shdr) (st : LoadSt) (rOffset : Nat) :
    Except ElfError LoadSt := do
  let sz := b.size
  let immOff := satAdd rOffset 4
  let (lo, hi) := text.fileRange
  if !text.nobits && lo ≤ rOffset && rOffset < hi then
    let hiOff := satAdd rOffset 12
    if satAdd immOff 4 > sz then throw .valueOutOfBounds
    let vaLo := rd st.img immOff 4
    if satAdd hiOff 4 > sz then throw .valueOutOfBounds
    let vaHi := rd st.img hiOff 4
    let refd := vaHi * 2 ^ 32 + vaLo
    if refd == 0 then throw .invalidVirtualAddress
    let refd := if refd < mmBytecode then satAdd refd mmBytecode else refd
    if satAdd immOff 4 > sz then throw .valueOutOfBounds
    let img := write32 st.img immOff refd
    if satAdd hiOff 4 > sz then throw .valueOutOfBounds
    return { st with img := write32 img hiOff (refd / 2 ^ 32) }
  else
    if satAdd immOff 4 > sz then throw .valueOutOfBounds
    let refd := satAdd (rd st.img immOff 4) mmBytecode
    if satAdd rOffset 8 > sz then throw .valueOutOfBounds
    return { st with img := storeLE st.img rOffset refd 8 }

/-- `R_BPF_64_32`: the immediate of a call becomes the key of a function
(symbol defined in the text) or of a syscall (otherwise). -/
def relocCall (cfg : Config) (b : ByteArray) (e : Ehdr) (li : LInfo) (vi : VInfo)
    (st : LoadSt) (rOffset rInfo : Nat) : Except ElfError LoadSt := do
  let immOff := satAdd rOffset 4
  let sym ← relSymbol b e li rInfo
  let some dstr := li.shndxDynstr | throw .unknownSymbol
  let name ← match getString b (nthShdr b e dstr) sym.name 64 with
    | .ok n => pure n
    | .error _ => throw .unknownSymbol
  let ts := vi.text
  let (st, key) ←
    if sym.isFunction && sym.value ≠ 0 then do
      if !(ts.addr ≤ sym.value ∧ sym.value < satAdd ts.addr ts.size) then
        throw .valueOutOfBounds
      register cfg vi.calldestsMax st (bytesEq name "entrypoint") ((sym.value - ts.addr) / 8)
    else do
      let key := murmur3 name
      if cfg.rejectBroken && !cfg.isSyscall key then throw .unresolvedSymbol
      pure (st, key)
  if satAdd immOff 4 > b.size then throw .valueOutOfBounds
  return { st with img := write32 st.img immOff key.toNat }

private def callImmOpcode : Nat := 0x85
private def callRelocationPlaceholder : Nat := 0xffffffff

/-- Rewrite relative calls to registered target keys. A `call -1` is left
for the dynamic relocations. -/
def fixupRelativeCalls (cfg : Config) (b : ByteArray) (vi : VInfo) : Except ElfError LoadSt := do
  let ts := vi.text
  let mut st : LoadSt := { img := b }
  let (lo, hi) := ts.fileRange
  let insnCnt := (hi - lo) / 8
  if ts.size + ts.offset > b.size then throw .valueOutOfBounds
  for i in [0:insnCnt] do
    let p := ts.offset + 8 * i
    let imm := rd st.img (p + 4) 4
    if rd st.img p 1 ≠ callImmOpcode || imm == callRelocationPlaceholder then continue
    let immI : Int := if imm ≥ 2 ^ 31 then (imm : Int) - 2 ^ 32 else imm
    let target : Int := (i : Int) + 1 + immI
    if target < 0 ∨ target ≥ insnCnt then throw .relativeJumpOutOfBounds
    let (st', key) ← register cfg vi.calldestsMax st false target.toNat
    st := st'
    if 8 * i + 4 + 4 > ts.size then throw .valueOutOfBounds
    st := { st with img := write32 st.img (p + 4) key.toNat }
  return st

/-- Firedancer `fd_sbpf_program_relocate`: fix up text calls first, then
read relocations from the original ELF and apply them in order to the modified image. -/
def relocate (cfg : Config) (b : ByteArray) (li : LInfo) (vi : VInfo) :
    Except ElfError LoadSt := do
  let mut st ← fixupRelativeCalls cfg b vi
  let e := Ehdr.read b
  for i in [0:li.dtRelSz / relSz] do
    let r := Rel.read b (li.dtRelOff + i * relSz)
    match r.info % 2 ^ 32 with
    | Elf.rBpf64Abs => st ← relocAbs b e li st r.offset r.info
    | Elf.rBpf64Relative => st ← relocRelative b vi.text st r.offset
    | Elf.rBpf64Call => st ← relocCall cfg b e li vi st r.offset r.info
    | _ => throw .unknownRelocation
  return st

/-- Firedancer `fd_sbpf_lenient_ro_layout`: highest end address of the
read-only sections, and those sections (by index) that have file data. -/
def roLayout (cfg : Config) (b : ByteArray) : Except ElfError (Nat × List Nat) := do
  let e := Ehdr.read b
  let names := nthShdr b e e.shstrndx
  let mut lowest := u64Max
  let mut highest := 0
  let mut fill := 0
  let mut invalidOffsets := false
  let mut slices : Array Nat := #[]
  for i in [0:e.shnum] do
    let sh := nthShdr b e i
    let some name := (getString b names sh.name 16).toOption | continue
    if !(bytesEq name ".text" || bytesEq name ".rodata" || bytesEq name ".data.rel.ro"
         || bytesEq name ".eh_frame") then continue
    if !invalidOffsets && sh.addr ≠ sh.offset then invalidOffsets := true
    let vaddrEnd := if sh.addr < mmBytecode then satAdd sh.addr mmBytecode else sh.addr
    if (cfg.rejectBroken && invalidOffsets) || vaddrEnd > mmStack then throw .valueOutOfBounds
    let (lo, hi) := sh.fileRange
    if hi > b.size then throw .valueOutOfBounds
    let len := hi - lo
    lowest := min lowest sh.addr
    highest := max highest (satAdd sh.addr len)
    fill := satAdd fill len
    if sh.nobits then continue
    slices := slices.push i
  if cfg.rejectBroken && satAdd lowest fill > highest then throw .valueOutOfBounds
  return (highest, slices.toList)

/-- Lenient peek and load (Agave `load_with_lenient_parser`). -/
def loadLenient (cfg : Config) (v : SbpfVersion) (b : ByteArray) : Except ElfError Loaded := do
  let li ← match lenientParse b with
    | .ok li => pure li
    | .error pe => throw pe.toElf
  let vi ← lenientValidate b
  let ts := vi.text
  if (cfg.rejectBroken && ts.addr ≠ ts.offset) || satAdd ts.addr mmBytecode ≥ mmStack then
    throw .valueOutOfBounds
  let e := Ehdr.read b
  let st ← relocate cfg b li vi
  let offset := e.entry - ts.addr
  if offset % 8 ≠ 0 then throw .invalidEntrypoint
  let (st, _) ← register cfg vi.calldestsMax { st with entryPc := none } true (offset / 8)
  -- Assemble the read-only image from the relocated copy.
  let (highest, slices) ← roLayout cfg b
  if highest > b.size then throw .valueOutOfBounds
  let mut ro := ByteArray.mk (Array.replicate highest 0)
  for i in slices do
    let sh := nthShdr b e i
    let (lo, hi) := sh.fileRange
    if hi > b.size then throw .valueOutOfBounds
    if hi - lo > highest then throw .valueOutOfBounds
    ro := st.img.copySlice lo ro sh.addr (hi - lo)
  return { version := v, image := ro, rodataSz := highest, textAt := vi.textOff
           textOff := vi.textOff, textCnt := vi.textCnt, textSz := vi.textSz
           entryPc := offset / 8
           calldests := st.calldests }

/-- Peek and load an sBPF ELF (Firedancer `fd_sbpf_elf_peek` followed by
`fd_sbpf_program_load`). -/
def load (cfg : Config) (b : ByteArray) : Except ElfError Loaded := do
  let vn ← readVersion cfg b
  let some v := SbpfVersion.ofNat? vn | throw .unsupportedSbpfVersion
  if v.stricterElfHeaders then
    match peekStrict b with
    | .ok si => return loadStrict v b si
    | .error pe => throw pe.toElf
  else loadLenient cfg v b

/-- The instruction words of a loaded program. -/
def Loaded.textWords (l : Loaded) : Array UInt64 :=
  (Array.range l.textCnt).map fun i => UInt64.ofNat (rd l.image (l.textAt + 8 * i) 8)

end Svm.Elf

namespace Svm.Elf

/-- Firedancer `fd_prog_versions`: the range of sBPF versions that may be
loaded.  v0-v2 can be disabled by a feature (and re-enabled by another). -/
def versionRange (f : FeatureSet) : Nat × Nat :=
  let enableV0 := !f.active .disable_sbpf_v0_execution || f.active .reenable_sbpf_v0_execution
  (if enableV0 then 0 else 3, 3)

/-- Loader configuration for the given features. -/
def configFor (f : FeatureSet) (deploy : Bool) : Config :=
  let (minVersion, maxVersion) := versionRange f
  let keys := (registeredSyscalls f deploy).map symbolKey
  { rejectBroken := deploy, minVersion, maxVersion, isSyscall := fun k => keys.contains k }

end Svm.Elf
