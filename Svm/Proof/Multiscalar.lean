import Svm.Spec.Crypto.Multiscalar

/-! The algebraic meaning of the coordinate evaluation schedule. This proof
uses ordinary additive monoid laws; the separate executable refinement does
not require such laws or identify different Edwards coordinate tuples. -/
namespace Svm.Crypto.Multiscalar
open Lean.Grind AddCommMonoid NatModule

variable {M : Type} [NatModule M]

private def weighted (ts : List (Nat × M)) (coeff : Nat → Nat) : M :=
  (ts.map fun (k, p) => coeff k • p).sum

private theorem weighted_cons (t : Nat × M) (ts : List (Nat × M)) (f : Nat → Nat) :
    weighted (t :: ts) f = f t.1 • t.2 + weighted ts f := by cases t; rfl

private theorem weighted_zero (ts : List (Nat × M)) : weighted ts (fun _ => 0) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa only [weighted, List.map_cons, List.sum_cons, zero_nsmul, zero_add] using ih

private theorem weighted_add (ts : List (Nat × M)) (f g : Nat → Nat) :
    weighted ts f + weighted ts g = weighted ts (fun k => f k + g k) := by
  induction ts with
  | nil => exact add_zero _
  | cons t ts ih =>
    simp only [weighted_cons, add_nsmul, ← ih]
    simp only [add_assoc, add_left_comm]

private theorem weighted_scale (ts : List (Nat × M)) (f : Nat → Nat) (n : Nat) :
    n • weighted ts f = weighted ts (fun k => n * f k) := by
  induction ts with
  | nil => exact nsmul_zero _
  | cons t ts ih =>
    simp only [weighted_cons, nsmul_add, mul_nsmul, ih]

private theorem digitSum_eq (terms : Array (Nat × M)) (width col j : Nat) :
    digitSum 0 (· + ·) terms width col j =
      weighted terms.toList (fun k => if digit width col k = j+1 then 1 else 0) := by
  rw [digitSum, ← Array.foldl_toList]
  suffices ∀ (ts : List (Nat × M)) (acc : M),
      ts.foldl (fun a t => if digit width col t.1 = j+1 then a+t.2 else a) acc =
        acc + weighted ts (fun k => if digit width col k = j+1 then 1 else 0) by
    simpa only [zero_add] using this terms.toList 0
  intro ts
  induction ts with
  | nil => exact fun acc => (add_zero acc).symm
  | cons t ts ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases h : digit width col t.1 = j+1 <;>
      simp [weighted, h, zero_nsmul, one_nsmul, zero_add, add_assoc]

private theorem multiples_eq (terms : Array (Nat × M)) (width col n : Nat) (suffix acc : M) :
    addMultiples (· + ·) (digitSum 0 (· + ·) terms width col) n suffix acc =
      acc + n • suffix + weighted terms.toList (fun k => if digit width col k ≤ n then digit width col k else 0) := by
  induction n generalizing suffix acc with
  | zero =>
    have h (k : Nat) : (if digit width col k ≤ 0 then digit width col k else 0) = 0 := by split <;> omega
    simp only [addMultiples, zero_nsmul, add_zero, h, weighted_zero]
  | succ n ih =>
    rw [addMultiples, ih, nsmul_add, add_one_nsmul]
    let s := digitSum 0 (· + ·) terms width col n
    have regroup (lower : M) :
        acc + (suffix + s) + (n • suffix + n • s) + lower =
          acc + (n • suffix + suffix) + ((n+1) • s + lower) := by
      rw [add_one_nsmul]
      simp only [add_assoc, add_comm, add_left_comm]
    rw [regroup, show s = _ from digitSum_eq terms width col n, weighted_scale, weighted_add]
    congr 2
    funext k
    split <;> split <;> simp_all <;> omega

private theorem shift_eq (width : Nat) (a : M) :
    width.repeat (fun p => p + p) a = (2^width) • a := by
  induction width generalizing a with
  | zero => exact (one_nsmul a).symm
  | succ w ih =>
    rw [Nat.repeat, ih, Nat.pow_succ, mul_nsmul, add_one_nsmul 1, one_nsmul, nsmul_add]

private theorem column_value (terms : Array (Nat × M)) (width col : Nat) (acc : M) :
    addColumn 0 (· + ·) terms width col acc = (2^width) • acc + weighted terms.toList (digit width col) := by
  have bound (k : Nat) : digit width col k ≤ 2^width - 1 := by
    have := Nat.mod_lt (k >>> (width * col)) (Nat.two_pow_pos width)
    unfold digit; omega
  simp [addColumn, multiples_eq, shift_eq, nsmul_zero, add_zero, bound]

private theorem value (terms : Array (Nat × M)) (width n : Nat) (acc : M) :
    evaluate 0 (· + ·) terms width n acc =
      ((2^width)^n) • acc + weighted terms.toList (fun k => k % (2^width)^n) := by
  induction n generalizing acc with
  | zero => simp [evaluate, one_nsmul, Nat.mod_one, weighted_zero, add_zero]
  | succ n ih =>
    rw [evaluate, ih, column_value, nsmul_add, ← mul_nsmul, add_assoc, weighted_scale, weighted_add, Nat.pow_succ]
    congr 2
    funext k
    rw [Nat.mod_mul, digit, Nat.shiftRight_eq_div_pow, Nat.pow_mul, Nat.add_comm]

/-- The evaluator denotes the termwise scalar sum for scalars fitting its columns. -/
theorem evaluate_eq_sum (terms : Array (Nat × M)) (width n : Nat)
    (fit : ∀ t ∈ terms, t.1 < (2^width)^n) :
    evaluate 0 (· + ·) terms width n 0 = linearCombination terms := by
  rw [value, nsmul_zero, zero_add]
  unfold weighted linearCombination
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Nat.mod_eq_of_lt (fit t (Array.mem_def.mpr ht))]

/-- Both schedules used by the verifier include every bit of each 253-bit scalar. -/
theorem sum253_eq_linearCombination (terms : Array (Nat × M)) (fit : ∀ t ∈ terms, t.1 < 2^253) :
    sum253 0 (· + ·) terms = linearCombination terms := by
  unfold sum253
  apply evaluate_eq_sum
  intro t ht
  apply Nat.lt_of_lt_of_le (fit t ht)
  split <;> decide

end Svm.Crypto.Multiscalar
