import Svm.Spec.Runtime.Pubkey

namespace Svm

/-- A finite address map: the keys in order of their last occurrence, and
the value at each address. The spec does not prescribe a lookup index. -/
structure PubkeyMap (α : Type) where
  keys : List Pubkey := []
  get? : Pubkey → Option α := fun _ => none

namespace PubkeyMap

def getD (map : PubkeyMap α) (key : Pubkey) (fallback : α) : α :=
  (map.get? key).getD fallback

/-- Add an earlier row to the map of the remaining rows. A duplicate
combines its value with the later value without moving the key. -/
def prepend (map : PubkeyMap α) (key : Pubkey) (value : α) (combine : α → α → α) : PubkeyMap α :=
  let later := map.get? key
  let combined := later.elim value (combine value)
  { keys := if later.isSome then map.keys else key :: map.keys
    get? := fun query => if key == query then some combined else map.get? query }

def ofArrayWith (rows : Array β) (entry : β → Pubkey × α) (combine : α → α → α) : PubkeyMap α :=
  rows.foldr (fun row map => let (key, value) := entry row; map.prepend key value combine) {}

/-- With repeated keys, the last row supplies the value. -/
def ofArray (rows : Array β) (entry : β → Pubkey × α) : PubkeyMap α :=
  ofArrayWith rows entry (fun _ later => later)

def sumBy (rows : Array β) (entry : β → Pubkey × Nat) : PubkeyMap Nat :=
  ofArrayWith rows entry (· + ·)

end PubkeyMap
end Svm
