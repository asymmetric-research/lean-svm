import Svm.Proof.Memory
import Svm.Examples.PToken.TransferBlock

/-! Amount-field readback for the contiguous input ABI of the transfer
fast path. The bytes, balances, transfer amount and remaining VM state are
symbolic. Relating this layout to the caller's account keys and proving
entry and exit of the block belong to the instruction-level proof. -/
namespace Svm.Examples.PToken

namespace FlatTransfer

/-- Offsets in this instruction's input buffer, including the ABI headers. -/
abbrev sourceOffset := 0xa0
abbrev destOffset := 0x29a8

def input (b : ByteArray) : Array InputRegion :=
  #[{ vaddrOffset := 0, data := b, addressSpaceReserved := b.size, writable := true }]

def wordAt (b : ByteArray) (off : Nat) : U64 := BitVec.ofNat 64 (loadLE b off 8)

private theorem wordAt_toNat (b : ByteArray) (off : Nat) :
    (wordAt b off).toNat = loadLE b off 8 :=
  Nat.mod_eq_of_lt (loadLE_lt b off 8)

private theorem bytes_eq {mem : Memory} {b : ByteArray} (h : mem.input = input b) :
    mem.bytes (.input 0) = b := by
  simp [Memory.bytes, h, input]

private theorem store_input {mem : Memory} {b : ByteArray} (h : mem.input = input b)
    (off : Nat) (v : U64) :
    (mem.store ⟨.input 0, off⟩ 8 v).input = input (storeLE b off v.toNat 8) := by
  simp [Memory.store, Memory.setBytes, bytes_eq h, h, input]

private theorem translate_field {mem : Memory} {b : ByteArray} (h : mem.input = input b)
    (cfg : MemCfg) (addr : U64) (off : Nat) (write : Bool)
    (hr : addr.toNat / 2^32 = 4) (ho : addr.toNat % 2^32 = off)
    (hb : off+8 ≤ b.size) :
    mem.translate cfg addr 8 write = some ⟨.input 0, off⟩ := by
  have hlt : off < b.size := by omega
  have hrem : ¬ b.size-off < 8 := by omega
  simp [Memory.translate, Memory.inputIdx, h, input, hr, ho, hlt, hrem]

/-- The final buffer contains an exact debit and credit, and every byte
outside the two amount fields survives both stores. -/
theorem readback (p : Program) (m : Machine) (b : ByteArray) (supply : U64) (rest : Nat)
    (code : HasTransferBlock p) (flat : p.vasAdjust = false)
    (pc : m.pc = 5183) (base : m.getReg 1 = inputRegionStart)
    (layout : m.mem.input = input b) (len : destOffset+8 ≤ b.size)
    (sourceReg : m.getReg 3 = wordAt b sourceOffset)
    (supplyInv : SupplyInvariant (wordAt b sourceOffset) (wordAt b destOffset) supply rest)
    (enough : m.getReg 2 ≤ wordAt b sourceOffset) :
    ∃ m', Steps p 5 m m' ∧ m'.pc = 5188 ∧
      let out := m'.mem.bytes (.input 0)
      loadLE out sourceOffset 8 + (m.getReg 2).toNat = loadLE b sourceOffset 8 ∧
      loadLE out destOffset 8 = loadLE b destOffset 8 + (m.getReg 2).toNat ∧
      out.size = b.size ∧
      ∀ i < b.size, (i < sourceOffset ∨ sourceOffset+8 ≤ i) →
        (i < destOffset ∨ destOffset+8 ≤ i) → out.get! i = b.get! i := by
  let s := wordAt b sourceOffset
  let d := wordAt b destOffset
  let a := m.getReg 2
  let src : Loc := ⟨.input 0, sourceOffset⟩
  let dst : Loc := ⟨.input 0, destOffset⟩
  let afterDebit := storeLE b sourceOffset (s-a).toNat 8
  have hsrcLen : sourceOffset+8 ≤ b.size :=
    Nat.le_trans (by decide : sourceOffset+8 ≤ destOffset+8) len
  have hmem₁ : (m.mem.store src 8 (s-a)).input = input afterDebit :=
    store_input layout sourceOffset (s-a)
  have hlen₁ : destOffset+8 ≤ afterDebit.size := by simpa [afterDebit] using len
  have hsrc := translate_field layout p.memCfg (inputRegionStart + 0xa0#64)
    sourceOffset true (by decide) (by decide) hsrcLen
  have hdst := translate_field hmem₁ p.memCfg (inputRegionStart + 0x29a8#64)
    destOffset
  have hdload : (m.mem.store src 8 (s-a)).load dst 8 = d := by
    simp only [Memory.load, dst, bytes_eq hmem₁, afterDebit, d, wordAt]
    rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by decide)]
  obtain ⟨m', steps, pc', mem', _⟩ := transfer_block p m s d a supply rest src dst
    code flat pc sourceReg rfl (by simpa only [base] using hsrc)
    (by simpa only [base] using hdst false (by decide) (by decide) hlen₁)
    (by simpa only [base] using hdst true (by decide) (by decide) hlen₁)
    hdload supplyInv enough
  have hout : m'.mem.bytes (.input 0) = storeLE afterDebit destOffset (d+a).toNat 8 := by
    rw [mem']
    exact bytes_eq (store_input hmem₁ destOffset (d+a))
  obtain ⟨debit, credit, _⟩ := transfer_conserves s d supply a rest supplyInv enough
  refine ⟨m', steps, pc', ?_⟩
  dsimp only
  rw [hout]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by decide)]
    rw [loadLE_storeLE_self b _ _ _ hsrcLen (s-a).isLt]
    exact debit.trans (wordAt_toNat b sourceOffset)
  · rw [loadLE_storeLE_self _ _ _ _ hlen₁ (d+a).isLt, credit, wordAt_toNat]
  · simp [afterDebit]
  · intro i _ hs hd
    rw [getByte_storeLE_outside _ _ _ _ _ hd, getByte_storeLE_outside _ _ _ _ _ hs]

end FlatTransfer
end Svm.Examples.PToken
