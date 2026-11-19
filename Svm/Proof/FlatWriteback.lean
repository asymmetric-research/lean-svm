import Svm.Spec.Runtime.Deserialize

/-! Copy-back for the aligned ABI with one contiguous input descriptor. -/
namespace Svm.FlatInput

/-- Descriptor for a single copied region covering the serialization buffer. -/
def descriptor (n : Nat) : RegionDesc :=
  { bufOff := 0, regionSz := n, addressSpaceReserved := n, writable := true,
    vaddrOffset := 0, account := none, direct := false }

/-- The serializer supplied one descriptor. Copy-back consequently reads
only the first VM region. Its data length suffices to recover the entire
output without any assumptions about the final region's metadata. -/
theorem bufferAfter_of_size {sr : Serialized} {mem : Memory}
    (flat : sr.regions = #[descriptor sr.buffer.size])
    (size : (mem.bytes (.input 0)).size = sr.buffer.size) :
    sr.bufferAfter mem.input = mem.bytes (.input 0) := by
  cases entries : mem.input.toList with
  | nil =>
    have empty : mem.input = #[] := Array.toList_inj.mp entries
    have initial : sr.buffer.size = 0 := by simpa [Memory.bytes, empty] using size.symm
    simp [Serialized.bufferAfter, Memory.bytes, empty, flat, ByteArray.size_eq_zero_iff.mp initial]
  | cons r rs =>
    have first : mem.input[0]? = some r := by rw [← Array.getElem?_toList, entries]; rfl
    have bytes : mem.bytes (.input 0) = r.data := by simp [Memory.bytes, first]
    have paired : sr.regions.zip mem.input = #[(descriptor sr.buffer.size, r)] := by
      apply Array.toList_inj.mp
      simp [flat, entries]
    rw [bytes] at size ⊢
    unfold Serialized.bufferAfter
    rw [paired]
    change r.data.copySlice 0 sr.buffer 0 r.data.size = r.data
    rw [ByteArray.copySlice_eq_append]
    simp only [ByteArray.size_data, Nat.zero_add, Nat.sub_zero, Nat.min_self,
      ByteArray.extract_zero_size, ← size]
    simp

end Svm.FlatInput
