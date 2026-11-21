import Svm.Spec.Runtime.PubkeyMap

/-! Materialize the reward map once. The first address byte selects a short
chain; lookup still compares the full `Pubkey`. The traversal order is kept
separately, so it agrees with the spec even when addresses collide. -/
namespace Svm.Exec.PubkeyMap

private abbrev Buckets (α : Type) := Vector (List (Pubkey × α)) 256

private def bucket (key : Pubkey) : Fin 256 :=
  (key.bytes[0]'(by rw [key.size_eq]; decide)).toFin

private structure Index (α : Type) where
  keys : List Pubkey := []
  buckets : Buckets α := Vector.replicate 256 []

private def view (index : Index α) : Svm.PubkeyMap α :=
  ⟨index.keys, fun key => index.buckets[(bucket key).val].lookup key⟩

private def prepend (index : Index α) (key : Pubkey) (value : α) (combine : α → α → α) : Index α :=
  let pos := bucket key
  let later := index.buckets[pos.val].lookup key
  let combined := later.elim value (combine value)
  { keys := if later.isSome then index.keys else key :: index.keys
    buckets := index.buckets.modify pos fun rows => (key, combined) :: rows.filter (·.1 != key) }

private theorem lookup_filter (rows : List (Pubkey × α)) {key query : Pubkey} (h : query ≠ key) :
    (rows.filter (·.1 != key)).lookup query = rows.lookup query := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨k, v⟩ := row
    by_cases hk : k = key
    · subst k
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, ih]
    · simp [hk, List.lookup_cons, ih]

private theorem view_prepend (index : Index α) (key : Pubkey) (value : α) (combine) :
    view (prepend index key value combine) = (view index).prepend key value combine := by
  unfold view prepend Svm.PubkeyMap.prepend
  congr 1
  funext query
  by_cases h : query = key
  · subst query
    simp
  · simp only [Vector.getElem_modify, beq_eq_false_iff_ne.mpr (Ne.symm h), Bool.false_eq_true, ite_false]
    split
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, lookup_filter _ h]
    · rfl

def ofArrayWith (rows : Array β) (entry : β → Pubkey × α) (combine : α → α → α) : Svm.PubkeyMap α :=
  view (rows.foldr (fun row index => let (key, value) := entry row; prepend index key value combine) {})

/-- Equality of both the ordered keys and the lookup function at every
address, for any duplicate-key policy and any input. -/
@[csimp] theorem ofArrayWith_eq : @Svm.PubkeyMap.ofArrayWith = @ofArrayWith := by
  funext β α rows entry combine
  have empty : view ({} : Index α) = {} := by
    unfold view
    congr 1
    funext key
    simp
  unfold Svm.PubkeyMap.ofArrayWith ofArrayWith
  rw [← empty]
  apply Array.foldr_hom
  intro row index
  cases entry row with
  | mk key value => exact (view_prepend index key value combine).symm

end Svm.Exec.PubkeyMap
