import Svm.Spec.Loader.Elf
import Svm.Exec.Memory

namespace Svm.Elf

/-- `readWord b off 8` unrolled (`readWord_eight`), without the eight
recursive calls per word. -/
def readWord8 (b : ByteArray) (off : Nat) : UInt64 :=
  let g (k : Nat) : UInt64 := (b.get! (off + k)).toUInt64
  g 0 + 256 * (g 1 + 256 * (g 2 + 256 * (g 3 + 256 * (g 4 + 256 * (g 5 + 256 * (g 6 + 256 * (g 7 + 256 * 0)))))))

theorem readWord_eight (b : ByteArray) (off : Nat) : readWord b off 8 = readWord8 b off := by
  simp only [readWord, readWord8, Nat.add_assoc, Nat.add_zero]

/-- `Loaded.textWords` as compiled (`textWords_eq_textWordsFast`). -/
def Loaded.textWordsFast (l : Loaded) : Array UInt64 :=
  (Array.range l.textCnt).map fun i => readWord8 l.image (l.textAt + 8 * i)

@[csimp] theorem textWords_eq_textWordsFast : @Loaded.textWords = @Loaded.textWordsFast := by
  funext l
  unfold Loaded.textWords Loaded.textWordsFast
  apply congrArg (fun (f : Nat → UInt64) => (Array.range l.textCnt).map f)
  funext i
  rw [loadLE64_eq_readWord, readWord_eight]

/-! ## Headers read in place

The spec reads each header with its codec.  These read the fields at their
offsets, without the codec's intermediate results; `simp` unfolds the codec to
check each offset. -/

private theorem ite_none_neg {c : Prop} [Decidable c] (h : ¬ c) (x : Option α) :
    (if c then none else x) = x := by
  simp [h]

section
open Bincode Codec
private theorem record_dec (p : Fields s s) : (record p).dec = p.dec := rfl
private theorem bind_dec (p : Fields s a) (f : a → Fields s β) (r : Rd) :
    (p >>= f).dec r = (p.dec r).bind fun w => (f w.1).dec w.2 := rfl
private theorem field_dec (get : s → a) (c : Codec a) : (field get c).dec = c.dec := rfl
private theorem pure_dec (x : a) (r : Rd) : (pure x : Fields s a).dec r = some (x, r) := rfl
end

private theorem uint_at (n : Nat) (b : ByteArray) (pos : Nat) : (Bincode.Codec.uint n).dec { b, pos } =
    if b.size < pos + n then none else some (loadLE b pos n, { b, pos := pos + n }) := rfl

private theorem skip_at (n : Nat) (b : ByteArray) (pos : Nat) : (Bincode.Codec.skip n).dec { b, pos } =
    if b.size < pos + n then none else some ((), { b, pos := pos + n }) := rfl

/-- What `readAt` reads: the codec's value in a buffer that is long enough and
has the same bytes. -/
private theorem readAt_pad [Inhabited α] (c : Bincode.Codec α) (width : Nat) (b : ByteArray) (pos : Nat) :
    ∃ b' : ByteArray, pos + width ≤ b'.size ∧ (∀ p n, loadLE b' p n = loadLE b p n) ∧
      c.readAt width b pos = match c.dec { b := b', pos } with
        | some (x, _) => x
        | none => default := by
  refine ⟨if pos + width ≤ b.size then b else b ++ Bytes.zeros (pos + width - b.size), ?_, ?_, rfl⟩
  · split
    · assumption
    · have hz : (Bytes.zeros (pos + width - b.size)).size = pos + width - b.size := Array.size_replicate ..
      rw [ByteArray.size_append, hz]
      omega
  · intro p n
    split
    · rfl
    · exact Bytes.loadLE_append_zeros ..

section
open Bincode Codec
/-- A field read in bounds, then the rest of the record. -/
private theorem uint_step (get : s → Nat) (n : Nat) (f : Nat → Fields s β) (b : ByteArray) (pos : Nat)
    (h : pos + n ≤ b.size) :
    (field get (uint n) >>= f).dec { b, pos } = (f (loadLE b pos n)).dec { b, pos := pos + n } := by
  simp only [bind_dec, field_dec, uint_at, ite_none_neg (Nat.not_lt.mpr h), Option.bind_some]

private theorem skip_step (get : s → Unit) (n : Nat) (f : Unit → Fields s β) (b : ByteArray) (pos : Nat)
    (h : pos + n ≤ b.size) :
    (field get (skip n) >>= f).dec { b, pos } = (f ()).dec { b, pos := pos + n } := by
  simp only [bind_dec, field_dec, skip_at, ite_none_neg (Nat.not_lt.mpr h), Option.bind_some]
end

/-- Unfold a header codec into its reads, then read the fields in turn: each
read is in bounds and finds the bytes of the original buffer.

Each step consumes one field, so `omega` only sees one bound at a time.
Unfolding every read before discharging the bounds took 15 GB on `Ehdr`. -/
macro "read_fields" codec:ident hl:ident : tactic => `(tactic| (
  simp (disch := omega) only [$codec:ident, record_dec, Bincode.Codec.u8, Bincode.Codec.u16,
    Bincode.Codec.u32, Bincode.Codec.u64, uint_step, skip_step, pure_dec]
  simp only [$hl:ident, Nat.add_assoc, Nat.reduceAdd, Nat.zero_add]))

def Ehdr.readFast (b : ByteArray) (off : Nat) : Ehdr :=
  { magic := loadLE b off 4, elfClass := loadLE b (off + 4) 1, dataEncoding := loadLE b (off + 5) 1
    identVersion := loadLE b (off + 6) 1, osabi := loadLE b (off + 7) 1, identPad := loadLE b (off + 8) 8
    type := loadLE b (off + 16) 2, machine := loadLE b (off + 18) 2, version := loadLE b (off + 20) 4
    entry := loadLE b (off + 24) 8, phoff := loadLE b (off + 32) 8, shoff := loadLE b (off + 40) 8
    flags := loadLE b (off + 48) 4, ehsize := loadLE b (off + 52) 2, phentsize := loadLE b (off + 54) 2
    phnum := loadLE b (off + 56) 2, shentsize := loadLE b (off + 58) 2, shnum := loadLE b (off + 60) 2
    shstrndx := loadLE b (off + 62) 2 }

@[csimp] theorem Ehdr.read_eq_readFast : @Ehdr.read = @Ehdr.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Ehdr.codec ehdrSz b off
  simp only [ehdrSz] at hs
  rw [Ehdr.read, e, Ehdr.readFast]
  read_fields Ehdr.codec hl

def Phdr.readFast (b : ByteArray) (off : Nat) : Phdr :=
  { type := loadLE b off 4, flags := loadLE b (off + 4) 4, offset := loadLE b (off + 8) 8
    vaddr := loadLE b (off + 16) 8, paddr := loadLE b (off + 24) 8, filesz := loadLE b (off + 32) 8
    memsz := loadLE b (off + 40) 8 }

@[csimp] theorem Phdr.read_eq_readFast : @Phdr.read = @Phdr.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Phdr.codec phdrSz b off
  simp only [phdrSz] at hs
  rw [Phdr.read, e, Phdr.readFast]
  read_fields Phdr.codec hl

def Shdr.readFast (b : ByteArray) (off : Nat) : Shdr :=
  { name := loadLE b off 4, type := loadLE b (off + 4) 4, flags := loadLE b (off + 8) 8
    addr := loadLE b (off + 16) 8, offset := loadLE b (off + 24) 8, size := loadLE b (off + 32) 8 }

@[csimp] theorem Shdr.read_eq_readFast : @Shdr.read = @Shdr.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Shdr.codec shdrSz b off
  simp only [shdrSz] at hs
  rw [Shdr.read, e, Shdr.readFast]
  read_fields Shdr.codec hl

def Sym.readFast (b : ByteArray) (off : Nat) : Sym :=
  { name := loadLE b off 4, info := loadLE b (off + 4) 1, value := loadLE b (off + 8) 8 }

@[csimp] theorem Sym.read_eq_readFast : @Sym.read = @Sym.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Sym.codec symSz b off
  simp only [symSz] at hs
  rw [Sym.read, e, Sym.readFast]
  read_fields Sym.codec hl

def Rel.readFast (b : ByteArray) (off : Nat) : Rel := { offset := loadLE b off 8, info := loadLE b (off + 8) 8 }

@[csimp] theorem Rel.read_eq_readFast : @Rel.read = @Rel.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Rel.codec relSz b off
  simp only [relSz] at hs
  rw [Rel.read, e, Rel.readFast]
  read_fields Rel.codec hl

def Dyn.readFast (b : ByteArray) (off : Nat) : Dyn := { tag := loadLE b off 8, value := loadLE b (off + 8) 8 }

@[csimp] theorem Dyn.read_eq_readFast : @Dyn.read = @Dyn.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Dyn.codec dynSz b off
  simp only [dynSz] at hs
  rw [Dyn.read, e, Dyn.readFast]
  read_fields Dyn.codec hl

end Svm.Elf
