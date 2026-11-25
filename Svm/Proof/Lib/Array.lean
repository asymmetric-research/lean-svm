/-!
# Array indexing

Moving between the ways an array is indexed in the model (`xs[i]?`,
`xs[i]!`), and what an array without duplicates gives: a key is at one
position only.
-/

namespace Svm

/-- An entry found with `[i]?` is the one `[i]!` returns. -/
theorem getBang_of_getElem? {α : Type} [Inhabited α] {xs : Array α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : xs[i]! = a := by
  have hlt : i < xs.size := (Array.getElem?_eq_some_iff.mp h).choose
  simp only [hlt, getElem!_pos]
  simpa [hlt] using h

/-- In an array without duplicates, an entry is at one position only. -/
theorem getElem?_inj_of_nodup {α : Type} {xs : Array α} (h : xs.toList.Nodup) {i j : Nat} {a : α}
    (hi : xs[i]? = some a) (hj : xs[j]? = some a) : i = j := by
  have hlt : i < xs.toList.length := (Array.getElem?_eq_some_iff.mp hi).choose
  exact (h.getElem?_inj hlt).mp (by simpa using hi.trans hj.symm)

/-- Two successful lookups in a duplicate-free table name the same value
exactly when they refer to the same physical slot. -/
theorem slots_eq_iff_values_eq {α : Type} {xs : Array α} (unique : xs.toList.Nodup)
    {i j : Nat} {a b : α} (left : xs[i]? = some a) (right : xs[j]? = some b) : i = j ↔ a = b := by
  constructor
  · intro same; exact Option.some.inj (left.symm.trans (same ▸ right))
  · intro same; exact getElem?_inj_of_nodup unique left (same ▸ right)

/-- In an array without duplicates, distinct positions hold distinct
entries. -/
theorem getBang_ne_of_nodup {α : Type} [Inhabited α] {xs : Array α} (h : xs.toList.Nodup) {i j : Nat}
    (hij : i ≠ j) (hi : i < xs.size) (hj : j < xs.size) : xs[i]! ≠ xs[j]! := by
  intro e
  apply hij
  rw [getElem!_pos xs i hi, getElem!_pos xs j hj] at e
  exact getElem?_inj_of_nodup h (a := xs[j]) (by simp [hi, e]) (by simp [hj])

/-- The spec reads arrays that run parallel to another with `getD`; the
proofs read them with `!`, which has the same value. -/
theorem getD_default {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : xs.getD i default = xs[i]! :=
  Array.getElem!_eq_getD.symm

theorem getD_zero (xs : Array Nat) (i : Nat) : xs.getD i 0 = xs[i]! := Array.getElem!_eq_getD.symm

/-- The runtime's check for duplicate keys (`AccountLoadedTwice`): no entry
occurs again later in the array.  What it establishes is `Nodup`. -/
theorem nodup_of_no_later_dup {α : Type} [BEq α] [LawfulBEq α] [Inhabited α] {xs : Array α}
    (h : ¬ ((List.finRange xs.size).any fun i => (xs.extract (i.1 + 1) xs.size).contains xs[i]) = true) :
    xs.toList.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt e
  apply h
  have hi' : i < xs.size := hi
  have hj' : j < xs.size := hj
  rw [List.any_eq_true]
  refine ⟨⟨i, hi'⟩, List.mem_finRange _, ?_⟩
  apply Array.contains_eq_true_of_mem
  rw [Array.mem_extract_iff_getElem]
  simp only [Fin.getElem_fin]
  refine ⟨j - (i + 1), by omega, ?_⟩
  have e' : i + 1 + (j - (i + 1)) = j := by omega
  simp only [e']
  simpa using e.symm

end Svm
