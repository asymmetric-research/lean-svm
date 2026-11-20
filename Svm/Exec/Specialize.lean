/-! A refinement packages executable code with a proof that it is the
specified function. In `⟨_, by ...⟩`, unfolding the specification and
rewriting a callee with its proved replacement determines the executable
witness. The proof is erased. Replay need not link the Lean elaborator. -/

abbrev Svm.Exec.Refinement {α : Type u} (spec : α) := { impl : α // impl = spec }

open Lean in
macro "compile_for_exec " original:ident " as " replacement:ident : command => do
  let eq := mkIdent (replacement.getId.appendAfter "_eq")
  `(section
    def $replacement : type_of% (@$original) :=
      (show Svm.Exec.Refinement (@$original) from ⟨_, by delta $original; rfl⟩).val
    @[csimp] theorem $eq : @$original = @$replacement := rfl
    end)
