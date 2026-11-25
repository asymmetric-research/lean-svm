import Svm.Spec.Runtime.Context

/-! Additive observations of the transaction's account table. Count physical
slots once even when several instruction arguments refer to the same slot. -/
namespace Svm.AccountTable

/-- Natural-number value held in a physical account table. -/
def total (value : α → Nat) (table : Array α) : Nat := (table.map value).sum

/-- Complete inventories can differ by their order and by any number of
zero-balance keys without changing the total. -/
theorem total_eq_of_support (value : α → Nat) (xs ys : Array α)
    (hx : xs.toList.Nodup) (hy : ys.toList.Nodup)
    (cx : ∀ k, k ∉ xs → value k = 0) (cy : ∀ k, k ∉ ys → value k = 0) :
    total value xs = total value ys := by
  let pos := fun k => value k != 0
  have trim (ks : List α) : ((ks.filter pos).map value).sum = (ks.map value).sum := by
    induction ks with
    | nil => rfl
    | cons k ks ih => by_cases h : value k = 0 <;> simp [pos, h, ih] at *
  have same : (xs.toList.filter pos).Perm (ys.toList.filter pos) := by
    apply (List.perm_ext_iff_of_nodup (hx.filter _) (hy.filter _)).mpr
    intro k
    simp only [List.mem_filter, Array.mem_toList_iff]
    constructor <;> rintro ⟨_, h⟩
    · exact ⟨Classical.byContradiction fun n => (bne_iff_ne.mp h) (cy k n), h⟩
    · exact ⟨Classical.byContradiction fun n => (bne_iff_ne.mp h) (cx k n), h⟩
  simpa only [trim, total, ← Array.sum_toList, Array.toList_map] using (same.map value).sum_nat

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

/-- The balance of any listed account is bounded by the inventory total. -/
theorem member_le_total (value : α → Nat) {table : Array α} {key : α} (listed : key ∈ table) :
    value key ≤ total value table := by
  obtain ⟨i, slot⟩ := Array.mem_iff_getElem?.mp listed
  have entry : (table.map value)[i]? = some (value key) := by simp [Array.getElem?_map, slot]
  have remove := total_set id 0 entry
  simp only [total, Array.map_id, id_eq, Nat.add_zero] at remove
  change value key ≤ (table.map value).sum
  omega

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

/-- Extend the support of a finite account inventory, retaining its order. -/
def insertKey [DecidableEq α] (keys : Array α) (key : α) : Array α :=
  if key ∈ keys then keys else keys.push key

@[simp] theorem mem_insertKey [DecidableEq α] {keys : Array α} {key k : α} :
    k ∈ insertKey keys key ↔ k ∈ keys ∨ k = key := by
  unfold insertKey
  split <;> simp_all

theorem nodup_insertKey [DecidableEq α] {keys : Array α} (unique : keys.toList.Nodup) (key : α) :
    (insertKey keys key).toList.Nodup := by
  unfold insertKey
  split
  · exact unique
  · rename_i absent
    simp [List.nodup_append, unique]
    exact fun _ member same => absent (same ▸ member)

theorem total_insertKey [DecidableEq α] (value : α → Nat) (keys : Array α) (key : α)
    (zero : key ∉ keys → value key = 0) : total value (insertKey keys key) = total value keys := by
  unfold insertKey
  split
  · rfl
  · rename_i absent
    simp [total, zero absent]

/-- Integrate a change in two named accounts over a duplicate-free inventory.
All other pointwise observations are fixed. -/
theorem total_two_keys (before after : α → Nat) {keys : Array α} (unique : keys.toList.Nodup)
    {a b : α} (apart : a ≠ b) (first : a ∈ keys) (second : b ∈ keys)
    (other : ∀ k, a ≠ k → b ≠ k → after k = before k) :
    total after keys + (before a + before b) = total before keys + (after a + after b) := by
  obtain ⟨i, ai⟩ := Array.mem_iff_getElem?.mp first
  obtain ⟨j, bj⟩ := Array.mem_iff_getElem?.mp second
  have indices : i ≠ j := by intro same; subst j; exact apart (Option.some.inj (ai.symm.trans bj))
  have lookup (f : α → Nat) (k : Nat) : (keys.map f)[k]? = keys[k]?.map f := Array.getElem?_map
  have diff := total_after_two id indices (by rw [lookup, ai, Option.map_some])
    (by rw [lookup, bj, Option.map_some]) (by rw [lookup, ai, Option.map_some]) (by rw [lookup, bj, Option.map_some])
    (before := keys.map before) (after := keys.map after) (by
      intro k ni nj
      simp only [lookup]
      cases slot : keys[k]? with
      | none => rfl
      | some key =>
        have different {p : Nat} {v : α} (atP : keys[p]? = some v) (np : p ≠ k) : v ≠ key := by
          intro eq
          subst v
          have bound : p < keys.toList.length := (Array.getElem?_eq_some_iff.mp atP).choose
          exact np ((unique.getElem?_inj bound).mp (by simpa using atP.trans slot.symm))
        simp [other key (different ai ni) (different bj nj)])
  simpa only [id_eq, total, Array.map_id] using diff

end Svm.AccountTable
