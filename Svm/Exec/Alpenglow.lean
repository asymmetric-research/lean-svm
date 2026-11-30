import Std.Data.HashMap.Lemmas
import Svm.Exec.CompileForExec
import Svm.Spec.Chain

namespace Svm.Exec.Alpenglow
open Std

private def counts [BEq κ] [Hashable κ] (rows : List VoteStake) (key : VoteStake → κ)
    (init : HashMap κ Nat := {}) : HashMap κ Nat :=
  rows.foldl (fun t v => t.alter (key v) (fun n => some (n.getD 0 + 1))) init

private theorem counts_get [DecidableEq κ] [BEq κ] [LawfulBEq κ] [Hashable κ]
    (rows : List VoteStake) (key : VoteStake → κ) (q : κ) (init : HashMap κ Nat) :
    (counts rows key init).getD q 0 = init.getD q 0 + (rows.filter fun w => key w = q).length := by
  unfold counts
  induction rows generalizing init with
  | nil => simp
  | cons row tail ih =>
    rw [List.foldl_cons, ih]
    by_cases h : key row = q
    · simp [h, HashMap.getD_eq_getD_getElem?]; omega
    · simp [h, HashMap.getD_eq_getD_getElem?, HashMap.getElem?_alter]

private instance : Hashable Pubkey := ⟨fun k => hash k.bytes⟩

/-- Build both occurrence counts before filtering. Iterating the original
list preserves the order seen by the spec's sort, including ties. -/
def uniqueRankCandidates (cands : List VoteStake) : List VoteStake :=
  let bls := counts cands VoteStake.blsPubkey
  let nodes := counts cands VoteStake.node
  cands.filter fun v => bls.getD v.blsPubkey 0 = 1 && nodes.getD v.node 0 = 1

@[csimp] theorem uniqueRankCandidates_eq : Svm.Alpenglow.uniqueRankCandidates = uniqueRankCandidates := by
  funext cands
  simp [Svm.Alpenglow.uniqueRankCandidates, uniqueRankCandidates, counts_get]

compile_for_exec Svm.Alpenglow.ranked as ranked
compile_for_exec Svm.Alpenglow.plan as plan
compile_for_exec Svm.Alpenglow.apply as applyFooterPlan
compile_for_exec SlotBank.applyFooter as applyFooter

end Svm.Exec.Alpenglow
