import Svm.Spec.Basic

/-!
# Byte arrays

General facts about `ByteArray` that proofs about account data need.
-/

namespace ByteArray

/-- A byte array without bytes is the empty one. -/
theorem eq_empty_of_size_eq_zero {d : ByteArray} (h : d.size = 0) : d = ByteArray.empty := by
  apply ByteArray.ext
  exact Array.eq_empty_of_size_eq_zero h

/-- Every byte is zero. -/
def AllZero (d : ByteArray) : Prop := ∀ b ∈ d.data, b = 0

theorem allZero_replicate (n : Nat) : AllZero (ByteArray.mk (Array.replicate n 0)) := by
  intro b hb
  exact (Array.mem_replicate.mp hb).2

theorem allZero_append {a b : ByteArray} (ha : AllZero a) (hb : AllZero b) : AllZero (a ++ b) := by
  intro x hx
  rw [ByteArray.data_append, Array.mem_append] at hx
  rcases hx with h | h
  · exact ha x h
  · exact hb x h

theorem allZero_empty : AllZero ByteArray.empty := by
  intro b hb
  simp at hb

theorem extract_empty (i j : Nat) : ByteArray.empty.extract i j = ByteArray.empty := by
  apply eq_empty_of_size_eq_zero
  simp [ByteArray.size_extract]

/-- Growing an account without data (truncate to `n`, pad with zeros) gives
zeros. -/
theorem allZero_resize_of_empty {d : ByteArray} (n : Nat) (h : d.size = 0) :
    AllZero (d.extract 0 n ++ ByteArray.mk (Array.replicate (n - d.size) 0)) := by
  rw [eq_empty_of_size_eq_zero h, extract_empty]
  exact allZero_append allZero_empty (allZero_replicate _)

/-- No byte is nonzero (the form the owner-change check uses). -/
theorem allZero_of_any_ne_zero {d : ByteArray} (h : d.data.any (· ≠ 0) = false) : AllZero d := by
  intro b hb
  have := Array.any_eq_false'.mp h b hb
  simpa using this

end ByteArray

namespace Svm

/-- Copying a whole array over the start of another: the copy, then the
rest of the other. -/
theorem copySlice_prefix (src dest : ByteArray) :
    src.copySlice 0 dest 0 src.size = src ++ dest.extract src.size dest.size := by
  apply ByteArray.ext
  rw [ByteArray.data_append, ByteArray.data_extract]
  show dest.data.extract 0 0 ++ src.data.extract 0 (0 + src.size)
      ++ dest.data.extract (0 + min src.size (src.data.size - 0)) dest.data.size
    = src.data ++ dest.data.extract src.size dest.size
  have e : src.data.size = src.size := rfl
  have e' : dest.data.size = dest.size := rfl
  simp only [Nat.zero_add, Nat.sub_zero, e, e', Nat.min_self]
  rw [← e, Array.extract_size]
  simp

end Svm
