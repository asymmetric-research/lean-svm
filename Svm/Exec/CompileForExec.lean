import Lean.Elab.Command

/-! `compile_for_exec f as g` adds `g`, a copy of the definition `f`, and
compiles it: the compiler then applies the `@[csimp]` replacements proved since
`f` was compiled. `@[csimp] theorem g_eq : @f = @g` makes later callers of `f`
run `g`.

The copy keeps `f`'s value and reducibility height, so the kernel checks
`g_eq` by unfolding both sides once. Elaborating the copy with
`delta f; rfl` instead can send the kernel into evaluating closed terms of
`f`'s body: on `Alpenglow.plan` it derived a PDA with SHA-256 for 30 seconds.

This module links the Lean elaborator into executables that import it. -/

namespace Svm.Exec
open Lean Elab Command

elab "compile_for_exec " original:ident " as " replacement:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo original
  let some (.defnInfo d) := (← getEnv).find? name
    | throwErrorAt original "compile_for_exec: {name} is not a definition"
  let copy := (← getCurrNamespace) ++ replacement.getId
  liftCoreM <| addAndCompile <| .defnDecl { d with name := copy }
  addDeclarationRangesFromSyntax copy (← getRef) replacement
  let eq := mkIdent (replacement.getId.appendAfter "_eq")
  elabCommand (← `(@[csimp] theorem $eq : @$original = @$replacement := rfl))

end Svm.Exec
