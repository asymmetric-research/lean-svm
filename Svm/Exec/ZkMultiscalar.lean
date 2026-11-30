import Svm.Exec.Specialize
import Svm.Exec.CompileForExec
import Svm.Spec.Program.ZkElGamal

/-! Materialize the positive digit sums once per scalar column. The
refinement keeps every Edwards addition in the same order as the spec. -/
namespace Svm.Exec.ZkMultiscalar
open Crypto Crypto.Ed25519 Crypto.Multiscalar

private def insert (offset : Nat) (bins : Vector Point radix) (term : Nat × Point) : Vector Point radix :=
  let d := (term.1 >>> offset) % radix
  if d = 0 then bins else bins.modify d (·.add term.2)

private def lookup (bins : Vector Point radix) (j : Nat) : Point :=
  if h : j+1 < radix then bins[j+1] else Point.identity

private theorem lookup_insert (column j : Nat) (bins : Vector Point (2^width)) (term : Nat × Point) :
    lookup (insert (width * column) bins term) j =
      if digit width column term.1 = j+1 then (lookup bins j).add term.2 else lookup bins j := by
  have bounded : digit width column term.1 < 2^width := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold insert lookup digit at *
  by_cases hit : (term.1 >>> (width * column)) % (2^width) = j+1
  · simp [hit, show j+1 < 2^width by omega]
  · by_cases zero : (term.1 >>> (width * column)) % (2^width) = 0 <;> simp [hit, zero]

private theorem lookup_buckets (terms : Array (Nat × Point)) (width column j : Nat) :
    lookup (terms.foldl (insert (width * column)) (Vector.replicate (2^width) Point.identity)) j =
      digitSum Point.identity Point.add terms width column j := by
  unfold digitSum
  have init : lookup (Vector.replicate (2^width) Point.identity) j = Point.identity := by
    simp [lookup]
  have h := Array.foldl_hom (xs := terms) (init := Vector.replicate (2^width) Point.identity)
    (g₁ := insert (width * column)) (g₂ := fun p t => if digit width column t.1 = j+1 then p.add t.2 else p)
    (fun bins => lookup bins j) (fun b t => (lookup_insert column j b t).symm)
  simpa only [init] using h.symm

private def addColumnFast (terms : Array (Nat × Point)) (width column : Nat) (acc : Point) : Point :=
  let radix := 2^width
  let bins := terms.foldl (insert (width * column)) (Vector.replicate radix Point.identity)
  addMultiples Point.add (lookup bins) (radix - 1) Point.identity (width.repeat (fun p => p.add p) acc)

private theorem column_eq (terms width column acc) :
    addColumnFast terms width column acc = addColumn Point.identity Point.add terms width column acc := by
  dsimp only [addColumnFast, addColumn]
  rw [funext (lookup_buckets terms width column)]

private def evaluateFast (terms : Array (Nat × Point)) (width : Nat) : Nat → Point → Point
  | 0, acc => acc
  | n+1, acc => evaluateFast terms width n (addColumnFast terms width n acc)

private theorem evaluate_eq (terms width n acc) :
    evaluate Point.identity Point.add terms width n acc = evaluateFast terms width n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => rw [evaluate, evaluateFast, column_eq, ih]

private def indexed : Refinement Zk.msm := ⟨_, by
  funext terms
  unfold Zk.msm sum253
  rw [evaluate_eq]⟩

def msm := indexed.val

@[csimp] theorem msm_eq : Zk.msm = msm := indexed.property.symm

def vanishes (terms : Array (Nat × Point)) : Bool := Ed25519.Ristretto.isIdentity (msm terms)

@[csimp] theorem vanishes_eq : Zk.vanishes = vanishes := by
  funext terms
  rw [Zk.vanishes, msm_eq, vanishes]

compile_for_exec Zk.equation as equation
compile_for_exec Zk.pubkeyValidity as pubkeyValidity
compile_for_exec Zk.zeroCiphertext as zeroCiphertext
compile_for_exec Zk.equality as equality
compile_for_exec Zk.percentageWithCap as percentageWithCap
compile_for_exec Zk.grouped as grouped
compile_for_exec Zk.rangeProof as rangeProof
compile_for_exec ZkElGamal.Op.verify as verify
compile_for_exec ZkElGamal.verifyContext as verifyContext
compile_for_exec ZkElGamal.execute as execute

end Svm.Exec.ZkMultiscalar
