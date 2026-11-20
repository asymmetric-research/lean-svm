import Svm.Spec.Features

namespace Svm.FeatureSet

/-- `ofList` as compiled (`ofList_eq_ofListFast`): `active` reads a table
indexed by constructor, built once per set, instead of searching the list
at every query. -/
def ofListFast (fs : List Feature) : FeatureSet :=
  let tbl : Array Bool := (Array.range Feature.all.size).map fun i => fs.contains (Feature.ofNat i)
  { active := fun f => tbl[f.ctorIdx]?.getD (fs.contains f) }

@[csimp] theorem ofList_eq_ofListFast : @ofList = @ofListFast := by
  funext fs
  simp only [ofList, ofListFast, FeatureSet.mk.injEq, and_true]
  funext f
  rw [Array.getElem?_map, Array.getElem?_range]
  split <;> simp [Feature.ofNat_ctorIdx]

end Svm.FeatureSet
