import Svm.Spec.Loader.Elf

namespace Svm.Elf

/-- `rd` in 64-bit arithmetic; exact for `n ≤ 8`. -/
def rd64 (b : ByteArray) (off : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => (byteAt b off).toUInt64 + 256 * rd64 b (off + 1) n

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


/-- A copy of `rd` for the reads `rd64` does not cover. -/
def rdWide (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (byteAt b off).toNat + 256 * rdWide b (off + 1) n

def rdFast (b : ByteArray) (off n : Nat) : Nat :=
  if n ≤ 8 then (rd64 b off n).toNat else rdWide b off n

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
  unfold Loaded.textWords Loaded.textWordsFast
  apply congrArg (fun (f : Nat → UInt64) => (Array.range l.textCnt).map f)
  funext i
  rw [← rd64_eight, ← rd64_toNat _ _ 8 (by decide), UInt64.ofNat_toNat]

/-! ## Headers read in place

The spec reads each header with its codec.  These read the fields at their
offsets, without the codec's intermediate results; `simp` unfolds the codec to
check each offset. -/

theorem rd_eq_loadLE (b : ByteArray) (off n : Nat) : rd b off n = loadLE b off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [rd, loadLE, ih, byteAt]
    congr 2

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

/-- Unfold a header codec into its reads, then read the fields in turn: each
read is in bounds and finds the bytes of the original buffer. -/
macro "read_fields" codec:ident hl:ident : tactic => `(tactic|
  simp (disch := omega) only [$codec:ident, record_dec, bind_dec, field_dec, pure_dec, Bincode.Codec.u8,
    Bincode.Codec.u16, Bincode.Codec.u32, Bincode.Codec.u64, uint_at, skip_at, ite_none_neg, Option.bind_some,
    $hl:ident, rd_eq_loadLE, Nat.add_assoc, Nat.reduceAdd, Nat.zero_add])

def Ehdr.readFast (b : ByteArray) : Ehdr :=
  { magic := rd b 0 4, elfClass := rd b 4 1, dataEncoding := rd b 5 1, identVersion := rd b 6 1
    osabi := rd b 7 1, identPad := rd b 8 8, type := rd b 16 2, machine := rd b 18 2, version := rd b 20 4
    entry := rd b 24 8, phoff := rd b 32 8, shoff := rd b 40 8, flags := rd b 48 4, ehsize := rd b 52 2
    phentsize := rd b 54 2, phnum := rd b 56 2, shentsize := rd b 58 2, shnum := rd b 60 2
    shstrndx := rd b 62 2 }

@[csimp] theorem Ehdr.read_eq_readFast : @Ehdr.read = @Ehdr.readFast := by
  funext b
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Ehdr.codec ehdrSz b 0
  simp only [ehdrSz] at hs
  rw [Ehdr.read, e, Ehdr.readFast]
  read_fields Ehdr.codec hl

def Phdr.readFast (b : ByteArray) (off : Nat) : Phdr :=
  { type := rd b off 4, flags := rd b (off + 4) 4, offset := rd b (off + 8) 8
    vaddr := rd b (off + 16) 8, paddr := rd b (off + 24) 8, filesz := rd b (off + 32) 8
    memsz := rd b (off + 40) 8 }

@[csimp] theorem Phdr.read_eq_readFast : @Phdr.read = @Phdr.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Phdr.codec phdrSz b off
  simp only [phdrSz] at hs
  rw [Phdr.read, e, Phdr.readFast]
  read_fields Phdr.codec hl

def Shdr.readFast (b : ByteArray) (off : Nat) : Shdr :=
  { name := rd b off 4, type := rd b (off + 4) 4, flags := rd b (off + 8) 8
    addr := rd b (off + 16) 8, offset := rd b (off + 24) 8, size := rd b (off + 32) 8 }

@[csimp] theorem Shdr.read_eq_readFast : @Shdr.read = @Shdr.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Shdr.codec shdrSz b off
  simp only [shdrSz] at hs
  rw [Shdr.read, e, Shdr.readFast]
  read_fields Shdr.codec hl

def Sym.readFast (b : ByteArray) (off : Nat) : Sym :=
  { name := rd b off 4, info := rd b (off + 4) 1, value := rd b (off + 8) 8 }

@[csimp] theorem Sym.read_eq_readFast : @Sym.read = @Sym.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Sym.codec symSz b off
  simp only [symSz] at hs
  rw [Sym.read, e, Sym.readFast]
  read_fields Sym.codec hl

def Rel.readFast (b : ByteArray) (off : Nat) : Rel := { offset := rd b off 8, info := rd b (off + 8) 8 }

@[csimp] theorem Rel.read_eq_readFast : @Rel.read = @Rel.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Rel.codec relSz b off
  simp only [relSz] at hs
  rw [Rel.read, e, Rel.readFast]
  read_fields Rel.codec hl

def Dyn.readFast (b : ByteArray) (off : Nat) : Dyn := { tag := rd b off 8, value := rd b (off + 8) 8 }

@[csimp] theorem Dyn.read_eq_readFast : @Dyn.read = @Dyn.readFast := by
  funext b off
  obtain ⟨b', hs, hl, e⟩ := readAt_pad Dyn.codec dynSz b off
  simp only [dynSz] at hs
  rw [Dyn.read, e, Dyn.readFast]
  read_fields Dyn.codec hl

end Svm.Elf
