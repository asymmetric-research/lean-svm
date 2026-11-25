import Svm.Proof.Lib.StateLogic
import Svm.Proof.Lib.StateAttr

/-!
# Proving program properties step by step

`inv_auto` proves a goal `Inv P m`, `InvAt P s m` or `OkAt Q s m` by
following the structure of `m`: binds, `let`s and join points, `if` and
`match`, loops, `try`/`catch`.  For a call of another program it uses the
lemmas labelled `inv` (`@[inv]`), which is how the lemmas of one program
are used by the proofs of its callers.

* `derive_inv_for Q sfx f` states and proves `∀ args, Inv Q (f args)` as
  `f_sfx`, labelled `inv`.
* `derive_ro f` states and proves that `f` leaves the state alone
  (`ReadOnly`) as `f_ro`; `inv_auto` then steps over a call of `f` in a
  pointwise goal without losing the state.
* What `inv_auto` cannot close is left as goals.  A library can add a last
  step for such goals by extending `inv_close` with `macro_rules`.
-/

namespace Svm

open Lean Elab Tactic Meta in
/-- Close the goal with a lemma labelled `inv`, and its hypotheses with
assumptions where possible. -/
elab "inv_leaf" : tactic => withMainContext do
  let names ← labelled `inv
  let g ← getMainGoal
  for n in names do
    let s ← saveState
    try
      let e ← mkConstWithFreshMVarLevels n
      let gs ← withReducible (g.apply e)
      let mut rest : List MVarId := []
      for g' in gs do
        if ← g'.isAssigned then continue
        try g'.assumption catch _ => rest := rest ++ [g']
      replaceMainGoal rest
      return
    catch _ => s.restore
  throwError "inv_leaf: no lemma labelled `inv` applies"

open Lean Elab Tactic Meta in
/-- A step on a goal whose program is `let x := v; b` (or a beta-redex,
which is reduced).  In an `Inv` goal, if `x` is a join point (a function
into the program monad), prove that `v` keeps the property once and go on
with `x` opaque, knowing only that: `do` blocks use the same join point on
several paths, and substituting it would repeat its proof on each.  Any
other `let`, and any `let` of a pointwise goal, is substituted. -/
elab "inv_let" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  let args := tgt.getAppArgs
  -- `Inv P m`, or `InvAt P s m` / `OkAt Q s m`: the program is the last argument.
  let mi ← if tgt.isAppOf ``Svm.Inv && args.size == 5 then pure 4
    else if (tgt.isAppOf ``Svm.InvAt || tgt.isAppOf ``Svm.OkAt) && args.size == 6 then pure 5
    else throwError "inv_let: not a program goal"
  let P := args[3]!
  let m := args[mi]!.consumeMData
  if m.isHeadBetaTarget then
    let g' ← g.replaceTargetDefEq (mkAppN tgt.getAppFn (args.set! mi m.headBeta))
    replaceMainGoal [g']
    return
  let .letE n T v b _ := m | throwError "inv_let: no `let`"
  let keeps (k : Expr) : MetaM Expr :=
    forallTelescope T fun xs _ => do mkForallFVars xs (← mkAppM ``Svm.Inv #[P, mkAppN k xs])
  -- In a pointwise goal the join point may depend on the state: substitute.
  let jp? ← if mi == 5 then pure none else try
      let hv ← keeps v
      let rest ← withLocalDeclD n T fun k => do
        withLocalDeclD `hk (← keeps k) fun hk => do
          mkForallFVars #[k, hk] (mkAppN tgt.getAppFn (args.set! mi (b.instantiate1 k)))
      pure (some (hv, rest))
    catch _ => pure none
  match jp? with
  | some (hv, rest) =>
    let g1 ← mkFreshExprSyntheticOpaqueMVar hv
    let g2 ← mkFreshExprSyntheticOpaqueMVar rest
    g.assign (mkApp2 g2 v g1)
    replaceMainGoal [g1.mvarId!, g2.mvarId!]
  | none =>
    let g' ← g.replaceTargetDefEq (mkAppN tgt.getAppFn (args.set! mi (b.instantiate1 v)))
    replaceMainGoal [g']

open Lean Elab Tactic Meta in
/-- Close the goal with a hypothesis about a join point (see `inv_let`). -/
elab "inv_hyp" : tactic => withMainContext do
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isForall && ty.getForallBody.isAppOf ``Svm.Inv do continue
    let s ← saveState
    try
      let gs ← withReducible (g.apply d.toExpr)
      replaceMainGoal gs
      return
    catch _ => s.restore
  throwError "inv_hyp: no hypothesis applies"

/-- The last step of `inv_auto` on the goals it could not close.  Libraries
add alternatives with `macro_rules`; the most recent one that succeeds is
used. -/
syntax "inv_close" : tactic
macro_rules
  | `(tactic| inv_close) => `(tactic| fail "inv_close: no closing step applies")

/-- Prove `Inv P m`, `InvAt P s m` or `OkAt Q s m` by following the
structure of `m`, with the lemmas labelled `inv` and the given terms for
its steps.  Goals it cannot prove are left open. -/
syntax "inv_auto" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| inv_auto) => `(tactic| inv_auto [])
  | `(tactic| inv_auto [$ts,*]) => do
    let user ← ts.getElems.mapM fun t => `(tactic| with_reducible apply $t)
    let pre ← #[`(tactic| intro _), `(tactic| inv_let), `(tactic| inv_leaf)].mapM id
    let mid ← #[
      -- `Inv`
      `(tactic| with_reducible apply Inv.bind_get_and), `(tactic| with_reducible apply Inv.bind_get),
      `(tactic| with_reducible apply Inv.bind), `(tactic| with_reducible apply Inv.map),
      `(tactic| with_reducible apply Inv.tryCatch),
      `(tactic| with_reducible apply Inv.ite), `(tactic| with_reducible apply Inv.forIn_range),
      `(tactic| with_reducible apply Inv.forIn_list), `(tactic| with_reducible apply Inv.forIn_array),
      `(tactic| with_reducible apply Inv.forIn'_range), `(tactic| with_reducible apply Inv.forIn'_list),
      `(tactic| with_reducible exact Inv.pure _), `(tactic| with_reducible exact Inv.throw _),
      `(tactic| with_reducible exact Inv.get),
      -- `InvAt` and `OkAt`: reads keep the state the proof is about.
      `(tactic| with_reducible apply InvAt.bind_get), `(tactic| with_reducible exact InvAt.throw_bind),
      `(tactic| with_reducible apply InvAt.pure_bind), `(tactic| with_reducible exact InvAt.throw _),
      `(tactic| with_reducible exact InvAt.pure _), `(tactic| with_reducible apply InvAt.modify),
      `(tactic| with_reducible exact InvAt.bind_fails (by inv_leaf)),
      `(tactic| with_reducible exact InvAt.fails (by inv_leaf)),
      `(tactic| with_reducible refine InvAt.bind_value (by inv_leaf) ?_),
      `(tactic| with_reducible refine InvAt.bind_reads (by inv_leaf) ?_),
      `(tactic| with_reducible refine InvAt.bind_ro (by intro _; inv_leaf) ?_),
      `(tactic| with_reducible exact OkAt.bind_fails (by inv_leaf)),
      `(tactic| with_reducible exact OkAt.fails (by inv_leaf)),
      `(tactic| with_reducible refine OkAt.bind_value (by inv_leaf) ?_),
      `(tactic| with_reducible refine OkAt.bind_reads (by inv_leaf) ?_),
      `(tactic| with_reducible refine OkAt.bind_ro (by intro _; inv_leaf) ?_),
      `(tactic| with_reducible apply InvAt.bind),
      `(tactic| with_reducible apply OkAt.bind_get), `(tactic| with_reducible exact OkAt.throw_bind),
      `(tactic| with_reducible apply OkAt.pure_bind), `(tactic| with_reducible exact OkAt.throw _)].mapM id
    let post ← #[`(tactic| assumption),
      `(tactic| inv_hyp), `(tactic| with_reducible rfl),
      `(tactic| with_reducible apply Inv.modify), `(tactic| with_reducible apply Inv.set),
      `(tactic| split), `(tactic| dsimp -zeta only),
      -- A conjunction of properties, at a step known for each separately.
      `(tactic| with_reducible apply Inv.and),
      `(tactic| with_reducible apply InvAt.of_inv)].mapM id
    let alts := pre ++ user ++ mid ++ post
    `(tactic| (repeat' (first $[| $alts:tactic]*)
               all_goals try inv_close))

/-- `∀ args, P (f args)`: the statement that the program `f` has a
property `P`, for the derive commands. -/
def programStmt (f : Lean.Syntax) (P : Lean.Expr → Lean.MetaM Lean.Expr) : Lean.Elab.TermElabM Lean.Expr := do
  let c ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo f
  let e ← Lean.Meta.mkConstWithFreshMVarLevels c
  let ty ← Lean.Meta.inferType e
  Lean.Meta.withReducible <| Lean.Meta.forallTelescopeReducing ty fun xs _ => Lean.Meta.withDefault do
    let stmt ← try P (Lean.mkAppN e xs)
      catch _ => throwError "{f}: not a program in `ExceptT ε (StateM σ)`"
    Lean.Meta.mkForallFVars xs stmt

open Lean Elab Term Meta in
/-- `∀ args, Inv Q (f args)`. -/
elab "inv_for% " q:term:max f:ident : term => do
  let Q ← elabTerm q none
  programStmt f fun m => mkAppM ``Svm.Inv #[Q, m]

open Lean Elab Term Meta in
/-- `∀ args, ReadOnly (f args)`. -/
elab "ro_stmt% " f:ident : term => programStmt f fun m => mkAppM ``Svm.ReadOnly #[m]

/-- The name `<f>_<suffix>` of a derived lemma, `f`'s components joined. -/
def derivedName (f : Lean.Ident) (suffix : String) : Lean.Ident :=
  Lean.mkIdent (Lean.Name.mkSimple ("_".intercalate (f.getId.components.map toString) ++ "_" ++ suffix))

/-- State and prove `∀ args, Inv Q (f args)` by `inv_auto`; the theorem is
`<f>_<sfx>` and is labelled `inv`. -/
macro "derive_inv_for " q:term:max sfx:ident f:ident : command =>
  `(@[inv] theorem $(derivedName f (toString sfx.getId)) : inv_for% $q $f := by
      intros; unfold $f; inv_auto)

/-- State and prove that `f` leaves the state alone; the theorem is `<f>_ro`
and is labelled `inv`. -/
macro "derive_ro " f:ident : command =>
  `(@[inv] theorem $(derivedName f "ro") : ro_stmt% $f := by intros; intro _; unfold $f; inv_auto)

end Svm
