import Svm.Spec.Runtime.Context

/-! Additive observations of the transaction's account table. Count physical
slots once even when several instruction arguments refer to the same slot. -/
namespace Svm.AccountTable

/-- Natural-number value held in a physical account table. -/
def total (value : α → Nat) (table : Array α) : Nat := (table.map value).sum

private theorem list_set (value : α → Nat) (old new : α) (xs : List α) (i : Nat)
    (slot : xs[i]? = some old) :
    ((xs.set i new).map value).sum + value old = (xs.map value).sum + value new := by
  induction xs generalizing i with
  | nil => simp at slot
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at slot
      simp [slot, Nat.add_comm, Nat.add_left_comm]
    | succ i =>
      have h := ih i slot
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons] at h ⊢
      omega

/-- Replacing one slot changes the total by the change in that slot. The
additive statement also applies to decreases, without truncated subtraction. -/
theorem total_set (value : α → Nat) {table : Array α} {i : Nat} {old : α} (new : α)
    (slot : table[i]? = some old) :
    total value (table.setIfInBounds i new) + value old = total value table + value new := by
  simpa only [total, ← Array.sum_toList, Array.toList_map, Array.toList_setIfInBounds] using
    list_set value old new table.toList i (by simpa using slot)

/-- The sum of two distinct slots is bounded by the total, regardless of
the order of the accounts or the number of other slots. -/
theorem pair_le_total (value : α → Nat) {table : Array α} {i j : Nat} {a b : α}
    (apart : i ≠ j) (first : table[i]? = some a) (second : table[j]? = some b) :
    value a + value b ≤ total value table := by
  let weights := table.map value
  have wi : weights[i]? = some (value a) := by simp [weights, Array.getElem?_map, first]
  have wj : (weights.setIfInBounds i 0)[j]? = some (value b) := by
    simp [apart, weights, Array.getElem?_map, second]
  have debit := total_set id 0 wi
  have credit := total_set id 0 wj
  simp only [total, Array.map_id, id_eq, Nat.add_zero] at debit credit
  change value a + value b ≤ weights.sum
  omega

/-- A two-slot account frame suffices to transport an additive invariant.
Each of the two slots may change its value or its classification. -/
theorem total_after_two (value : α → Nat) {before after : Array α} {i j : Nat} {a b a' b' : α}
    (apart : i ≠ j) (oldI : before[i]? = some a) (oldJ : before[j]? = some b)
    (newI : after[i]? = some a') (newJ : after[j]? = some b')
    (other : ∀ k, i ≠ k → j ≠ k → after[k]? = before[k]?) :
    total value after + (value a + value b) = total value before + (value a' + value b') := by
  let first := before.setIfInBounds i a'
  have fitsI := (Array.getElem?_eq_some_iff.mp oldI).choose
  have fitsJ := (Array.getElem?_eq_some_iff.mp oldJ).choose
  have next : first[j]? = some b := by simp [first, apart, oldJ]
  have table : after = first.setIfInBounds j b' := by
    apply Array.ext_getElem?
    intro k
    by_cases hi : i = k
    · subst k
      simp [newI, first, Ne.symm apart, fitsI]
    · by_cases hj : j = k
      · subst k
        simp [newJ, first, fitsJ]
      · simp [other k hi hj, first, hi, hj]
  have h₁ := total_set value a' oldI
  have h₂ := total_set value b' next
  rw [table]
  change total value first + _ = _ at h₁
  omega

end Svm.AccountTable
