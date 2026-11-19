import Svm.Spec.Runtime.Pubkey

/-!
# Array indexing

Moving between the three ways an array is indexed in the model:
`xs[i]?`, `xs[i]!` and `xs.getD i d`.
-/

namespace Svm

/-- An entry found with `[i]?` is the one `[i]!` returns. -/
theorem getBang_of_getElem? {keys : Array Pubkey} {i : Nat} {k : Pubkey} (h : keys[i]? = some k) :
    keys[i]! = k := by
  have hlt : i < keys.size := by
    rcases Nat.lt_or_ge i keys.size with h' | h'
    · exact h'
    · simp [Array.getElem?_eq_none h'] at h
  simp only [hlt, getElem!_pos]
  simpa [hlt] using h

end Svm
