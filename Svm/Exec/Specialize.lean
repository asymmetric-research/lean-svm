/-! A refinement packages executable code with a proof that it is the
specified function. In `⟨_, by ...⟩`, unfolding the specification and
rewriting a callee with its proved replacement determines the executable
witness. The proof is erased. -/

abbrev Svm.Exec.Refinement {α : Type u} (spec : α) := { impl : α // impl = spec }
