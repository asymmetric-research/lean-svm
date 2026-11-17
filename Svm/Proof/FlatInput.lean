import Svm.Proof.Memory
import Svm.Spec.Runtime.Deserialize

/-! Address translation, field writes, and copy-back for the contiguous
input ABI. All offsets are relative to the start of the input buffer. -/

namespace Svm.FlatInput

/-- The writable region backing a contiguous serialization buffer. -/
def region (b : ByteArray) : InputRegion :=
  { vaddrOffset := 0, data := b, addressSpaceReserved := b.size, writable := true }

def regions (b : ByteArray) : Array InputRegion := #[region b]

theorem bytes_eq {m : Memory} {b : ByteArray} (layout : m.input = regions b) :
    m.bytes (.input 0) = b := by
  simp [Memory.bytes, layout, regions, region]

/-- Storing any width updates the bytes and preserves the flat layout. -/
theorem store {m : Memory} {b : ByteArray} (layout : m.input = regions b)
    (off n : Nat) (v : U64) :
    (m.store ⟨.input 0, off⟩ n v).input = regions (storeLE b off v.toNat n) := by
  simp [Memory.store, layout, regions, region, storeLE64_eq_storeLE]

/-- Translate an in-bounds field without unfolding the memory model.
`addrFits` keeps the offset in the input segment of the VM address space. -/
theorem translate {m : Memory} {b : ByteArray} (layout : m.input = regions b)
    (cfg : MemCfg) (off n : Nat) (write : Bool) (addrFits : off < 2^32)
    (inBounds : off + n ≤ b.size) :
    m.translate cfg (inputRegionStart + UInt64.ofNat off) n write =
      some ⟨.input 0, off⟩ := by
  have slot : m.input[0]? = some (region b) := by simp [layout, regions]
  have idx : m.inputIdx off = 0 := by
    simp [Memory.inputIdx, layout, regions, region]
    split <;> rfl
  simpa only [region, Nat.zero_add] using Memory.translate_input slot cfg off n write
    (by simpa [region] using addrFits) (by simpa [region] using idx) inBounds (by simp [region])

/-- Descriptor for a single copied region covering the serialization buffer. -/
def descriptor (n : Nat) : RegionDesc :=
  { bufOff := 0, regionSz := n, addressSpaceReserved := n, writable := true,
    vaddrOffset := 0, account := none, direct := false }

/-- A serialization with the flat descriptor supplies exactly this VM layout. -/
theorem inputRegions {sr : Serialized} (layout : sr.regions = #[descriptor sr.buffer.size])
    (t : TxnCtx) (instr : InstrInfo) : sr.inputRegions t instr = regions sr.buffer := by
  simp [Serialized.inputRegions, layout, descriptor, regions, region]

/-- Copying the flat region back after execution recovers all of its bytes. -/
theorem bufferAfter {sr : Serialized} (layout : sr.regions = #[descriptor sr.buffer.size])
    {out : ByteArray} (size : out.size = sr.buffer.size) :
    sr.bufferAfter (regions out) = out := by
  simp [Serialized.bufferAfter, layout, descriptor, regions, region]
  rw [ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_data, Nat.zero_add, Nat.sub_zero, Nat.min_self,
    ByteArray.extract_zero_size, ← size]
  simp

end Svm.FlatInput
