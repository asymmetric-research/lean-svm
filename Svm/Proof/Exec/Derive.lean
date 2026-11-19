import Svm.Proof.Exec.Rules
import Svm.Proof.Lib.StateTactic

/-!
# Deriving that programs keep account-table properties

`derive_inv f` states and proves, as `f_inv`, that the program `f` keeps
every `CtxInv` property of the transaction context:

  `∀ {W P} (hP : CtxInv W P) args, Keeps P (f args)`

with two context hypotheses added from the types of the arguments:

* for an instruction argument, `Running P instr`: it is the instruction on
  top of the stack, and its program is not the system program (the system
  program's lemmas, which know what it writes, are proved separately);
* for a loader environment, `InvokerKeeps P env.invoke`: the instructions
  the loader invokes keep `P`.

`derive_inv_plain` leaves out the first, for programs given an instruction
that is not the running one (an invocation being prepared).

`inv_close` is extended here: a store that `canDataBeChanged` allowed, by
code that is not the system program's, keeps the property.
-/

namespace Svm

open Lean Elab Term Meta in
/-- The statement of `derive_inv` (`running`: add `Running` for instruction
arguments). -/
def invStmt (f : Lean.Syntax) (running : Bool) : TermElabM Expr := do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let e ← mkConstWithFreshMVarLevels c
  let ty ← inferType e
  withLocalDecl `W .implicit (mkConst ``Svm.StoreRule) fun W => do
  withLocalDecl `P .implicit (← mkArrow (mkConst ``Svm.TxnCtx) (mkSort Level.zero)) fun P => do
  withLocalDecl `hP .default (← mkAppM ``Svm.CtxInv #[W, P]) fun hP => do
  withReducible <| forallTelescopeReducing ty fun xs _ => withDefault do
    let mut stmt ← try
        mkAppOptM ``Svm.Keeps #[none, none, none, none, some P, some (mkAppN e xs)]
      catch _ => throwError "{f}: not a program on a transaction context"
    for x in xs.reverse do
      if (← inferType x).isConstOf `Svm.LoaderV3.Env then
        let h ← mkAppM ``Svm.InvokerKeeps #[P, ← mkAppM `Svm.LoaderV3.Env.invoke #[x]]
        stmt ← mkArrow h stmt
      if running && (← inferType x).isConstOf ``Svm.InstrInfo then
        stmt ← mkArrow (← mkAppM ``Svm.Running #[P, x]) stmt
    mkForallFVars (#[W, P, hP] ++ xs) stmt

elab "inv_stmt% " f:ident : term => invStmt f true

elab "inv_stmt_plain% " f:ident : term => invStmt f false

/-- State and prove that `f` keeps every `CtxInv` property; the theorem is
`<f>_inv` and is labelled `inv`. -/
macro "derive_inv " f:ident : command =>
  `(@[inv] theorem $(derivedName f "inv") : inv_stmt% $f := by intros; unfold $f; inv_auto)

/-- As `derive_inv`, for a program whose instruction arguments are not the
running instruction. -/
macro "derive_inv_plain " f:ident : command =>
  `(@[inv] theorem $(derivedName f "inv") : inv_stmt_plain% $f := by intros; unfold $f; inv_auto)

/-- A store into an account that a check on the same state allowed. -/
macro_rules
  | `(tactic| inv_close) =>
    `(tactic| exact CtxInv.store_notSystem ‹_› (Running.notSystem ‹_›)
      (AllowedStore.of_checked _ (Running.onTop ‹_› _ ‹_›) ‹_› ‹_› (by with_reducible rfl)) ‹_›)

end Svm
