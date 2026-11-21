/-!
# Parallel evaluation

`Task.spawn f` is `⟨f ()⟩` in the logic, and the runtime evaluates `f` on
Lean's thread pool. A parallel map is therefore equal to the sequential one
by definition, and its proof needs no new axioms.

Everything a task captures is marked as shared between threads: its
reference counts become atomic and it can no longer be updated in place.
Callers pass small inputs, never a bank.
-/

namespace Svm.Exec

/-- `f ()`, evaluated on another thread when `par` holds. -/
def spawnIf (par : Bool) (f : Unit → α) : Task α := if par then Task.spawn f else .pure (f ())

@[simp] theorem spawnIf_get (par : Bool) (f : Unit → α) : (spawnIf par f).get = f () := by
  unfold spawnIf; split <;> rfl

/-- `xs.map f`, evaluating the elements in parallel. Every task is spawned
before the first result is awaited. -/
def parMap (f : α → β) (xs : List α) : List β :=
  (xs.map fun x => Task.spawn fun _ => f x).map Task.get

@[simp] theorem parMap_eq (f : α → β) (xs : List α) : parMap f xs = xs.map f := by
  simp [parMap, Task.spawn]

/-- `xs.map fun x => (f x, g x)`, with `f x` and `g x` as separate tasks. -/
def parMap2 (f : α → β) (g : α → γ) (xs : List α) : List (β × γ) :=
  (xs.map fun x => (Task.spawn fun _ => f x, Task.spawn fun _ => g x)).map fun t => (t.1.get, t.2.get)

@[simp] theorem parMap2_eq (f : α → β) (g : α → γ) (xs : List α) :
    parMap2 f g xs = xs.map fun x => (f x, g x) := by
  simp [parMap2, Task.spawn]

end Svm.Exec
