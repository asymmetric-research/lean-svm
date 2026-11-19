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

end Svm
