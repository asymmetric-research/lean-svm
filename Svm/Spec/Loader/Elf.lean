import Svm.Spec.Sbpf.Murmur3
import Svm.Spec.Sbpf.Version
import Svm.Spec.Syscall.Registry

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

def u64Max : Nat := 2 ^ 64 - 1
def satAdd (a b : Nat) : Nat := min (a + b) u64Max
def satMul (a b : Nat) : Nat := min (a * b) u64Max

/-- Byte at `i`, zero past the end. -/
def byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- Little-endian unsigned integer; out-of-range bytes read as zero (the
loader only reads after bounds checks). -/
def rd (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (byteAt b off).toNat + 256 * rd b (off + 1) n

/-! `rd` is compiled to machine words: up to eight bytes fit in a `UInt64`,
and that is every read the loader does.  The definition above stays the
specification; `rd_eq_rdFast` makes the compiler use `rdFast`. -/

/-- `rd` in 64-bit arithmetic; exact for `n ≤ 8`. -/
def rd64 (b : ByteArray) (off : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => (byteAt b off).toUInt64 + 256 * rd64 b (off + 1) n

/-- A copy of `rd` for the reads `rd64` does not cover. -/
def rdWide (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (byteAt b off).toNat + 256 * rdWide b (off + 1) n

def rdFast (b : ByteArray) (off n : Nat) : Nat :=
  if n ≤ 8 then (rd64 b off n).toNat else rdWide b off n

theorem rd_lt (b : ByteArray) (off n : Nat) : rd b off n < 256 ^ n := by
  induction n generalizing off with
  | zero => simp [rd]
  | succ n ih =>
    have h := ih (off + 1)
    have hb := (byteAt b off).toNat_lt
    simp only [rd, Nat.pow_succ]
    omega

theorem rd64_toNat (b : ByteArray) (off n : Nat) (hn : n ≤ 8) : (rd64 b off n).toNat = rd b off n := by
  induction n generalizing off with
  | zero => simp [rd64, rd]
  | succ n ih =>
    have h := ih (off + 1) (by omega)
    have hlt := rd_lt b (off + 1) n
    have hb := (byteAt b off).toNat_lt
    have hp : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h7 : (256 : Nat) ^ 7 = 72057594037927936 := by decide
    simp only [rd64, rd, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, h]
    have h256 : (256 : UInt64).toNat = 256 := by decide
    rw [h256]
    omega

theorem rdWide_eq (b : ByteArray) (off n : Nat) : rdWide b off n = rd b off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp [rdWide, rd, ih]

@[csimp] theorem rd_eq_rdFast : @rd = @rdFast := by
  funext b off n
  unfold rdFast
  split
  · exact (rd64_toNat b off n (by assumption)).symm
  · exact (rdWide_eq b off n).symm

def ehdrSz : Nat := 64
def phdrSz : Nat := 56
def shdrSz : Nat := 64
def symSz : Nat := 24
def relSz : Nat := 16
def dynSz : Nat := 16

def mmBytecode : Nat := 0x100000000
def mmStack : Nat := 0x200000000

structure Ehdr where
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

def Ehdr.read (b : ByteArray) : Ehdr :=
  { type := rd b 16 2, machine := rd b 18 2, version := rd b 20 4, entry := rd b 24 8
    phoff := rd b 32 8, shoff := rd b 40 8, flags := rd b 48 4, ehsize := rd b 52 2
    phentsize := rd b 54 2, phnum := rd b 56 2, shentsize := rd b 58 2, shnum := rd b 60 2
    shstrndx := rd b 62 2 }

structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  paddr : Nat
  filesz : Nat
  memsz : Nat

def Phdr.read (b : ByteArray) (off : Nat) : Phdr :=
  { type := rd b off 4, flags := rd b (off + 4) 4, offset := rd b (off + 8) 8
    vaddr := rd b (off + 16) 8, paddr := rd b (off + 24) 8, filesz := rd b (off + 32) 8
    memsz := rd b (off + 40) 8 }

structure Shdr where
  name : Nat
  type : Nat
  flags : Nat
  addr : Nat
  offset : Nat
  size : Nat

def Shdr.read (b : ByteArray) (off : Nat) : Shdr :=
  { name := rd b off 4, type := rd b (off + 4) 4, flags := rd b (off + 8) 8
    addr := rd b (off + 16) 8, offset := rd b (off + 24) 8, size := rd b (off + 32) 8 }

def shtNull : Nat := 0
def shtSymtab : Nat := 2
def shtStrtab : Nat := 3
def shtDynamic : Nat := 6
def shtNobits : Nat := 8
def shtDynsym : Nat := 11

def Shdr.nobits (s : Shdr) : Bool := s.type == shtNobits

/-- Firedancer `fd_shdr_get_file_range`: `(0, 0)` for `SHT_NOBITS`. -/
def Shdr.fileRange (s : Shdr) : Nat × Nat :=
  if s.nobits then (0, 0) else (s.offset, satAdd s.offset s.size)

structure Sym where
  name : Nat
  info : Nat
  value : Nat

def Sym.read (b : ByteArray) (off : Nat) : Sym :=
  { name := rd b off 4, info := rd b (off + 4) 1, value := rd b (off + 8) 8 }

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
  let flags := rd b 48 4
  let v := if flags < 5 then flags else 5
  if !(cfg.minVersion ≤ v ∧ v ≤ cfg.maxVersion) then throw .unsupportedSbpfVersion
  return v

/-! ## Strict loader (sBPF v3+) -/

structure StrictInfo where
  rodataSz : Nat
  textSz : Nat
  phdr0 : Phdr
  bytecode : Phdr

/-- Firedancer `fd_sbpf_elf_peek_strict`. -/
def peekStrict (b : ByteArray) : Except ParseError StrictInfo := do
  let sz := b.size
  if sz < ehdrSz then throw .outOfBounds
  let e := Ehdr.read b
  let phEnd := satAdd ehdrSz (satMul e.phnum phdrSz)
  let hdrErr :=
    rd b 0 4 ≠ 0x464c457f || rd b 4 1 ≠ 2 || rd b 5 1 ≠ 1 || rd b 6 1 ≠ 1 || rd b 7 1 ≠ 0
    || rd b 8 8 ≠ 0 || e.machine ≠ 247 || e.version ≠ 1 || e.phoff ≠ ehdrSz
    || e.ehsize ≠ ehdrSz || e.phentsize ≠ phdrSz || e.phnum == 0 || phEnd > sz
  if hdrErr then throw .invalidFileHeader
  let expVaddr : Nat → Nat := fun i => if i = 0 then 0 else mmBytecode
  let expFlags : Nat → Nat := fun i => if i = 0 then 4 else 1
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
      ph.type ≠ 1 || ph.flags ≠ expFlags ei || ph.offset ≠ expected || ph.offset ≥ sz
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

/-- Firedancer `fd_sbpf_lenient_elf_parse` (Agave `Elf64::parse`). -/
def lenientParse (b : ByteArray) : Except ParseError LInfo := do
  let sz := b.size
  if sz < ehdrSz then throw .outOfBounds
  let e := Ehdr.read b
  if rd b 0 4 ≠ 0x464c457f || rd b 4 1 ≠ 2 || rd b 5 1 ≠ 1 || rd b 6 1 ≠ 1 || e.version ≠ 1
      || e.ehsize ≠ ehdrSz || e.phentsize ≠ phdrSz || e.shentsize ≠ shdrSz
      || e.shstrndx ≥ e.shnum then
    throw .invalidFileHeader
  -- Program header table.
  let phStart := e.phoff
  let phEnd := phStart + e.phnum * phdrSz
  if phEnd > u64Max then throw .outOfBounds
  if overlap 0 ehdrSz phStart phEnd then throw .overlap
  if phEnd > sz then throw .outOfBounds
  if phStart % 8 ≠ 0 then throw .invalidAlignment
  -- Section header table.
  let shStart := e.shoff
  let shEnd := shStart + e.shnum * shdrSz
  if shEnd > u64Max then throw .outOfBounds
  if overlap 0 ehdrSz shStart shEnd then throw .overlap
  if overlap phStart phEnd shStart shEnd then throw .overlap
  if shEnd > sz then throw .outOfBounds
  if shStart % 8 ≠ 0 then throw .invalidAlignment
  if (nthShdr b e 0).type ≠ shtNull then throw .invalidSectionHeader
  let mut info : LInfo := {}
  -- Program headers: loadable segments sorted by address and in bounds.
  let mut vaddr := 0
  for i in [0:e.phnum] do
    let ph := nthPhdr b e i
    if ph.type ≠ 1 then
      if ph.type == 2 && info.phndxDyn.isNone then info := { info with phndxDyn := some i }
      continue
    if ph.vaddr < vaddr then throw .invalidProgramHeader
    if ph.offset + ph.filesz > u64Max then throw .outOfBounds
    if ph.offset + ph.filesz > sz then throw .outOfBounds
    vaddr := ph.vaddr
  -- Section headers: in file order, in bounds, not overlapping the tables.
  let mut offset := 0
  for i in [0:e.shnum] do
    let sh := nthShdr b e i
    if sh.nobits then continue
    if sh.type == shtDynamic && info.shndxDyn.isNone then info := { info with shndxDyn := some i }
    let s := sh.offset
    let en := sh.offset + sh.size
    if en > u64Max then throw .outOfBounds
    if overlap s en 0 ehdrSz then throw .overlap
    if overlap s en phStart phEnd then throw .overlap
    if overlap s en shStart shEnd then throw .overlap
    if s < offset then throw .sectionNotInOrder
    offset := en
    if en > sz then throw .outOfBounds
  -- Well-known sections by name.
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
  -- Dynamic table: the first PT_DYNAMIC if usable, else the first SHT_DYNAMIC.
  let mut dyn : Option (Nat × Nat) := none
  if let some pi := info.phndxDyn then
    let ph := nthPhdr b e pi
    let start := ph.offset
    let stop := (ph.offset + ph.filesz) % 2 ^ 64
    if !(stop < start || stop > sz || ph.filesz % dynSz ≠ 0 || start % 8 ≠ 0) then
      dyn := some (start, stop)
  if dyn.isNone then
    if let some si := info.shndxDyn then
      let sh := nthShdr b e si
      let stop := sh.offset + sh.size
      if stop > u64Max || sh.size % dynSz ≠ 0 || stop > sz || sh.offset % 8 ≠ 0 then
        throw .invalidDynamicSectionTable
      dyn := some (sh.offset, stop)
  let some (dStart, dStop) := dyn | return info
  let mut table : Array Nat := Array.replicate 35 0
  for i in [0:(dStop - dStart) / dynSz] do
    let tag := rd b (dStart + i * dynSz) 8
    if tag == 0 then break
    if tag ≥ 35 then continue
    table := table.set! tag (rd b (dStart + i * dynSz + 8) 8)
  -- Relocation table (DT_REL).
  let relVaddr := table[17]!
  if relVaddr ≠ 0 then
    if table[19]! ≠ relSz then throw .invalidDynamicSectionTable
    let size := table[18]!
    if size == 0 then throw .invalidDynamicSectionTable
    let mut found : Option Nat := none
    for i in [0:e.phnum] do
      let ph := nthPhdr b e i
      if ph.vaddr + ph.memsz > u64Max then throw .outOfBounds
      if ph.vaddr ≤ relVaddr && relVaddr < ph.vaddr + ph.memsz then
        let o := relVaddr - ph.vaddr + ph.offset
        if o > u64Max then throw .outOfBounds
        found := some o
        break
    let off ← match found with
      | some o => pure o
      | none =>
        match (List.range e.shnum).find? (fun i => (nthShdr b e i).addr == relVaddr) with
        | some i => pure (nthShdr b e i).offset
        | none => throw .invalidDynamicSectionTable
    if off + size > u64Max then throw .outOfBounds
    if size % relSz ≠ 0 || off + size > sz || off % 8 ≠ 0 then throw .invalidDynamicSectionTable
    info := { info with dtRelOff := off % 2 ^ 32, dtRelSz := size % 2 ^ 32 }
  -- Dynamic symbol table (DT_SYMTAB).
  let symVaddr := table[6]!
  if symVaddr ≠ 0 then
    match (List.range e.shnum).find? (fun i => (nthShdr b e i).addr == symVaddr) with
    | none => throw .invalidDynamicSectionTable
    | some i =>
      info := { info with shndxDynsymtab := some i }
      let sh := nthShdr b e i
      if sh.type ≠ shtSymtab && sh.type ≠ shtDynsym then throw .invalidSectionHeader
      if sh.offset + sh.size > u64Max then throw .outOfBounds
      if sh.size % symSz ≠ 0 then throw .invalidSize
      if sh.offset + sh.size > sz then throw .outOfBounds
      if sh.offset % 8 ≠ 0 then throw .invalidAlignment
  return info

structure VInfo where
  text : Shdr
  textOff : Nat
  textSz : Nat
  textCnt : Nat
  calldestsMax : Nat

/-- Firedancer `fd_sbpf_lenient_elf_validate` (Agave `Executable::validate`). -/
def lenientValidate (b : ByteArray) : Except ElfError VInfo := do
  let e := Ehdr.read b
  if rd b 4 1 ≠ 2 then throw .wrongClass
  if rd b 5 1 ≠ 1 then throw .wrongEndianness
  if rd b 7 1 ≠ 0 then throw .wrongAbi
  if e.machine ≠ 247 && e.machine ≠ 263 then throw .wrongMachine
  if e.type ≠ 3 then throw .wrongType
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
        (sh.flags % 4 == 3 && startsWith name ".data" && !startsWith name ".data.rel") then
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
    if sym.info % 16 == 2 && sym.value ≠ 0 then do
      if !(ts.addr ≤ sym.value ∧ sym.value < satAdd ts.addr ts.size) then
        throw .valueOutOfBounds
      register cfg vi.calldestsMax st (bytesEq name "entrypoint") ((sym.value - ts.addr) / 8)
    else do
      let key := murmur3 name
      if cfg.rejectBroken && !cfg.isSyscall key then throw .unresolvedSymbol
      pure (st, key)
  if satAdd immOff 4 > b.size then throw .valueOutOfBounds
  return { st with img := write32 st.img immOff key.toNat }

/-- Firedancer `fd_sbpf_program_relocate`. -/
def relocate (cfg : Config) (b : ByteArray) (li : LInfo) (vi : VInfo) :
    Except ElfError LoadSt := do
  let e := Ehdr.read b
  let ts := vi.text
  let mut st : LoadSt := { img := b }
  -- Relative calls: the immediate becomes the key of the target pc.
  let (lo, hi) := ts.fileRange
  let insnCnt := (hi - lo) / 8
  if ts.size + ts.offset > b.size then throw .valueOutOfBounds
  for i in [0:insnCnt] do
    let p := ts.offset + 8 * i
    let imm := rd st.img (p + 4) 4
    if rd st.img p 1 ≠ 0x85 || imm == 0xffffffff then continue
    let immI : Int := if imm ≥ 2 ^ 31 then (imm : Int) - 2 ^ 32 else imm
    let target : Int := (i : Int) + 1 + immI
    if target < 0 ∨ target ≥ insnCnt then throw .relativeJumpOutOfBounds
    let (st', key) ← register cfg vi.calldestsMax st false target.toNat
    st := st'
    if 8 * i + 4 + 4 > ts.size then throw .valueOutOfBounds
    st := { st with img := write32 st.img (p + 4) key.toNat }
  -- Dynamic relocations.
  for i in [0:li.dtRelSz / relSz] do
    let ro := li.dtRelOff + i * relSz
    let rOffset := rd b ro 8
    let rInfo := rd b (ro + 8) 8
    match rInfo % 2 ^ 32 with
    | 1 => st ← relocAbs b e li st rOffset rInfo
    | 8 => st ← relocRelative b ts st rOffset
    | 10 => st ← relocCall cfg b e li vi st rOffset rInfo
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
  (Array.range l.textCnt).map fun i => rd64 l.image (l.textAt + 8 * i) 8

/-- `rd64 b off 8` unrolled (`rd64_eight`), without the eight recursive
calls per word. -/
def rd64Word (b : ByteArray) (off : Nat) : UInt64 :=
  let g (k : Nat) : UInt64 := (byteAt b (off + k)).toUInt64
  g 0 + 256 * (g 1 + 256 * (g 2 + 256 * (g 3 + 256 * (g 4 + 256 * (g 5 + 256 * (g 6 + 256 * (g 7 + 256 * 0)))))))

theorem rd64_eight (b : ByteArray) (off : Nat) : rd64 b off 8 = rd64Word b off := by
  simp only [rd64, rd64Word, Nat.add_assoc, Nat.add_zero]

/-- `Loaded.textWords` as compiled (`textWords_eq_textWordsFast`). -/
def Loaded.textWordsFast (l : Loaded) : Array UInt64 :=
  (Array.range l.textCnt).map fun i => rd64Word l.image (l.textAt + 8 * i)

@[csimp] theorem textWords_eq_textWordsFast : @Loaded.textWords = @Loaded.textWordsFast := by
  funext l
  simp only [Loaded.textWords, Loaded.textWordsFast, rd64_eight]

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
