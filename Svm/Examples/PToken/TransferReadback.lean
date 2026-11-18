import Svm.Proof.FlatInput
import Svm.Examples.PToken.TransferBlock

/-! Amount-field readback for the contiguous input ABI of the transfer
fast path. The bytes, balances, transfer amount and remaining VM state are
symbolic. TransferExit and TransferWriteback compose these byte-frame
results with the actual serialization, VM return and transaction accounts. -/
namespace Svm.Examples.PToken

namespace FlatTransfer

abbrev tokenAccountSize := 165
abbrev amountOffset := 64
abbrev sourceDataOffset := 0x60
abbrev destDataOffset := 0x2968
abbrev sourceOffset := sourceDataOffset + amountOffset
abbrev destOffset := destDataOffset + amountOffset

abbrev input := FlatInput.regions
abbrev wordAt := readU64LE

/-- Exact mathematical debit and credit, the buffer length, and the frame
for all bytes outside the two amount fields. -/
def FieldsUpdated (b out : ByteArray) (amount : U64) : Prop :=
  loadLE out sourceOffset 8 + amount.toNat = loadLE b sourceOffset 8 ∧
  loadLE out destOffset 8 = loadLE b destOffset 8 + amount.toNat ∧
  out.size = b.size ∧
  ∀ i < b.size, (i < sourceOffset ∨ sourceOffset + 8 ≤ i) →
    (i < destOffset ∨ destOffset + 8 ≤ i) → out.get! i = b.get! i

/-- Read any untouched field, including the native tag and the account lengths. -/
theorem FieldsUpdated.read_other {b out : ByteArray} {amount : U64} (update : FieldsUpdated b out amount)
    (off n : Nat) (fits : off+n ≤ b.size) (src : off+n ≤ sourceOffset ∨ sourceOffset+8 ≤ off)
    (dst : off+n ≤ destOffset ∨ destOffset+8 ≤ off) : loadLE out off n = loadLE b off n :=
  loadLE_congr off n fun i lo hi => update.2.2.2 i (by omega) (by omega) (by omega)

/-- Preserve an entire disjoint slice, for example the authority account's
data. The argument also covers an empty slice. -/
theorem FieldsUpdated.keep {b out raw : ByteArray} {amount : U64} {off : Nat}
    (update : FieldsUpdated b out amount) (field : BytesAt b off raw)
    (src : off+raw.size ≤ sourceOffset ∨ sourceOffset+8 ≤ off)
    (dst : off+raw.size ≤ destOffset ∨ destOffset+8 ≤ off) : BytesAt out off raw := by
  apply field.of_frame (update.2.2.1 ▸ field.fits)
  intro i lo hi
  exact update.2.2.2 i (Nat.lt_of_lt_of_le hi field.fits) (by omega) (by omega)

section

variable (p : Program) (m : Machine) (b : ByteArray) (supply : U64) (rest : Nat)
    (code : HasTransferBlock p) (flat : p.vasAdjust = false)
    (pc : m.pc = 5183) (base : m.getReg 1 = inputRegionStart)
    (layout : m.mem.input = input b) (len : destOffset+8 ≤ b.size)
    (sourceReg : m.getReg 3 = wordAt b sourceOffset)
    (supplyInv : SupplyInvariant (wordAt b sourceOffset) (wordAt b destOffset) supply rest)
    (enough : m.getReg 2 ≤ wordAt b sourceOffset)

include code pc base layout len sourceReg supplyInv enough

/-- The VM still holds a single region after executing both stores. -/
theorem readback_state :
    ∃ m' out, Machine.Steps p 5 m m' ∧ m'.pc = 5188 ∧ m'.getReg 1 = m.getReg 1 ∧ m'.frames = m.frames ∧
      m'.mem.resizeDelta = m.mem.resizeDelta ∧
      m'.mem.input = input out ∧
      FieldsUpdated b out (m.getReg 2) := by
  let s := wordAt b sourceOffset
  let d := wordAt b destOffset
  let a := m.getReg 2
  let src : Loc := ⟨.input 0, sourceOffset⟩
  let dst : Loc := ⟨.input 0, destOffset⟩
  let afterDebit := storeLE b sourceOffset (s-a).toNat 8
  have hsrcLen : sourceOffset+8 ≤ b.size :=
    Nat.le_trans (by decide : sourceOffset+8 ≤ destOffset+8) len
  have hmem₁ : (m.mem.store src 8 (s-a)).input = input afterDebit :=
    FlatInput.store layout sourceOffset 8 (s-a)
  have hlen₁ : destOffset+8 ≤ afterDebit.size := by simpa [afterDebit] using len
  have hsrc := FlatInput.translate layout p.memCfg sourceOffset 8 true (by decide) hsrcLen
  have hdst := fun write => FlatInput.translate hmem₁ p.memCfg destOffset 8 write (by decide) hlen₁
  have hdload : (m.mem.store src 8 (s-a)).load dst 8 = d := by
    calc
      _ = m.mem.load dst 8 := Memory.load_store_disjoint (by decide)
      _ = d := by simp [Memory.load, dst, FlatInput.bytes_eq layout, d, readU64LE]
  obtain ⟨m', steps, pc', base', frames, mem', _⟩ := transfer_block_state p m s d a supply rest src dst
    code pc sourceReg rfl (by rw [base]; exact hsrc)
    (by rw [base]; exact hdst false)
    (by rw [base]; exact hdst true)
    hdload supplyInv enough
  obtain ⟨debit, credit, _⟩ := transfer_conserves s d supply a rest supplyInv enough
  refine ⟨m', _, steps, pc', base', frames, by rw [mem']; rfl, mem' ▸ FlatInput.store hmem₁ destOffset 8 (d+a), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by decide)]
    rw [loadLE_storeLE_self b _ _ _ hsrcLen (s-a).toNat_lt]
    exact debit.trans (readU64LE_toNat b sourceOffset)
  · rw [loadLE_storeLE_self _ _ _ _ hlen₁ (d+a).toNat_lt, credit, readU64LE_toNat]
  · simp [afterDebit]
  · intro i _ hs hd
    rw [getByte_storeLE_outside _ _ _ _ _ hd, getByte_storeLE_outside _ _ _ _ _ hs]

theorem readback_regions :
    ∃ m' out, Machine.Steps p 5 m m' ∧ m'.pc = 5188 ∧ m'.mem.input = input out ∧
      FieldsUpdated b out (m.getReg 2) := by
  obtain ⟨m', out, steps, next, _, _, _, regions, fields⟩ :=
    readback_state p m b supply rest code pc base layout len sourceReg supplyInv enough
  exact ⟨m', out, steps, next, regions, fields⟩

include flat in
set_option linter.unusedSectionVars false in
/-- Read back the exact debit, credit, and unchanged bytes in the original flat-mode formulation. -/
theorem readback :
    ∃ m', Machine.Steps p 5 m m' ∧ m'.pc = 5188 ∧ FieldsUpdated b (m'.mem.bytes (.input 0)) (m.getReg 2) := by
  obtain ⟨m', out, steps, next, regions, fields⟩ :=
    readback_regions p m b supply rest code pc base layout len sourceReg supplyInv enough
  exact ⟨m', steps, next, FlatInput.bytes_eq regions ▸ fields⟩

end

/-- The amount as read from a token account's 165-byte data slice. -/
def accountAmount (buf : ByteArray) (dataStart : Nat) : U64 :=
  readU64LE (buf.extract dataStart (dataStart + tokenAccountSize)) amountOffset

theorem accountAmount_eq (buf : ByteArray) (start : Nat)
    (bounds : start + tokenAccountSize ≤ buf.size) :
    accountAmount buf start = wordAt buf (start + amountOffset) := by
  exact readU64LE_extract _ _ _ _ (by simp [Nat.min_eq_left bounds, amountOffset, tokenAccountSize])

/-- If the block is entered with the given flat serialization, copying its
result back and extracting the two account-data slices yields exact balances. -/
theorem readback_serialized (p : Program) (m : Machine) (sr : Serialized)
    (t : TxnCtx) (instr : InstrInfo) (supply : U64) (rest : Nat)
    (code : HasTransferBlock p)
    (pc : m.pc = 5183) (base : m.getReg 1 = inputRegionStart)
    (desc : sr.regions = #[FlatInput.descriptor sr.buffer.size])
    (entry : m.mem.input = sr.inputRegions t instr)
    (len : destDataOffset + tokenAccountSize ≤ sr.buffer.size)
    (sourceReg : m.getReg 3 = accountAmount sr.buffer sourceDataOffset)
    (supplyInv : SupplyInvariant (accountAmount sr.buffer sourceDataOffset)
      (accountAmount sr.buffer destDataOffset) supply rest)
    (enough : m.getReg 2 ≤ accountAmount sr.buffer sourceDataOffset) :
    ∃ m', Machine.Steps p 5 m m' ∧ m'.pc = 5188 ∧
      let out := sr.bufferAfter m'.mem.input
      (accountAmount out sourceDataOffset).toNat + (m.getReg 2).toNat =
        (accountAmount sr.buffer sourceDataOffset).toNat ∧
      (accountAmount out destDataOffset).toNat =
        (accountAmount sr.buffer destDataOffset).toNat + (m.getReg 2).toNat := by
  have srcLen := Nat.le_trans (by decide : sourceDataOffset + tokenAccountSize ≤
    destDataOffset + tokenAccountSize) len
  have src := accountAmount_eq sr.buffer sourceDataOffset srcLen
  have dst := accountAmount_eq sr.buffer destDataOffset len
  rw [src] at sourceReg enough
  rw [src, dst] at supplyInv
  obtain ⟨m', out, steps, next, regions, debit, credit, size, _⟩ :=
    readback_regions p m sr.buffer supply rest code pc base
      (entry.trans (FlatInput.inputRegions desc t instr))
      (Nat.le_trans (by decide : destOffset + 8 ≤ destDataOffset + tokenAccountSize) len)
      sourceReg supplyInv enough
  refine ⟨m', steps, next, ?_⟩
  dsimp only
  rw [regions, FlatInput.bufferAfter desc size, src, dst,
    accountAmount_eq out sourceDataOffset (size ▸ srcLen), accountAmount_eq out destDataOffset (size ▸ len)]
  simpa only [wordAt, readU64LE_toNat] using And.intro debit credit

end FlatTransfer
end Svm.Examples.PToken
