import Svm.Proof.Memory

/-! Byte equality outside a write footprint. Restricting a frame to a slice
changes the offsets, so account-relative proofs need no VM addresses. -/
namespace Svm

structure ByteFrame (before after : ByteArray) (writes : Nat → Prop) : Prop where
  size_eq : after.size = before.size
  outside : ∀ i < before.size, ¬ writes i → after.get! i = before.get! i

namespace ByteFrame

def span (off width i : Nat) : Prop := off ≤ i ∧ i < off + width

/-- Express the same frame with an allowed footprint in the observer's coordinates. -/
theorem weaken {b out : ByteArray} {writes allowed : Nat → Prop} (f : ByteFrame b out writes)
    (covers : ∀ i < b.size, writes i → allowed i) : ByteFrame b out allowed :=
  ⟨f.size_eq, fun i room elsewhere => f.outside i room (fun hit => elsewhere (covers i room hit))⟩

theorem extract {b out : ByteArray} {writes : Nat → Prop} (f : ByteFrame b out writes)
    (start stop : Nat) :
    ByteFrame (b.extract start stop) (out.extract start stop) (fun i => writes (start+i)) := by
  have size : (out.extract start stop).size = (b.extract start stop).size := by
    simp only [ByteArray.size_extract, f.size_eq]
  refine ⟨size, ?_⟩
  intro i hi unchanged
  have hi' := hi
  rw [ByteArray.size_extract] at hi'
  have bound : start+i < b.size := by omega
  rw [getByte_extract out start stop i (size ▸ hi), getByte_extract b start stop i hi]
  exact f.outside (start+i) bound unchanged

theorem read {b out : ByteArray} {writes : Nat → Prop} (f : ByteFrame b out writes)
    (off width : Nat) (room : off+width ≤ b.size) (disjoint : ∀ i, span off width i → ¬ writes i) :
    loadLE out off width = loadLE b off width :=
  loadLE_congr off width fun i lo hi => f.outside i (by omega) (disjoint i ⟨lo,hi⟩)

theorem keep {b out field : ByteArray} {writes : Nat → Prop} (f : ByteFrame b out writes)
    {off : Nat} (h : BytesAt b off field) (disjoint : ∀ i, span off field.size i → ¬ writes i) :
    BytesAt out off field :=
  h.of_frame (f.size_eq ▸ h.fits) fun i lo hi =>
    f.outside i (Nat.lt_of_lt_of_le hi h.fits) (disjoint i ⟨lo,hi⟩)

end ByteFrame
end Svm
