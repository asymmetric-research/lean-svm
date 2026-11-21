import Svm.Spec.Basic

/-! A radix expansion of `Σ kᵢ Pᵢ`. The operations are parameters: Edwards
coordinates and the scalar weights of an addition chain can use the same
expansion. No algebraic laws for raw coordinate tuples are assumed. -/
namespace Svm.Crypto.Multiscalar

/-- The group equation's left-hand side, `Σ [kᵢ]Pᵢ`. `sum253_eq_linearCombination`
in `Svm.Proof.Multiscalar` relates the concrete evaluation schedule to this
sum in any commutative additive monoid. -/
def linearCombination [Zero α] [Add α] [SMul Nat α] (terms : Array (Nat × α)) : α :=
  (terms.toList.map fun (k, p) => k • p).sum

def digit (width column k : Nat) : Nat := (k >>> (width * column)) % (2 ^ width)

/-- Sum the points whose scalar has the specified positive digit in this
column, in input order. Index `j` denotes digit `j+1`. -/
def digitSum (zero : α) (add : α → α → α) (terms : Array (Nat × α)) (width column j : Nat) : α :=
  terms.foldl (fun sum (k, point) => if digit width column k = j+1 then add sum point else sum) zero

/-- Add `1·S₁ + 2·S₂ + ... + n·Sₙ` to `acc`: visiting the digit sums
from high to low includes `Sⱼ` in exactly `j` successive suffix sums. -/
def addMultiples (add : α → α → α) (sums : Nat → α) : Nat → α → α → α
  | 0, _, acc => acc
  | j+1, suffix, acc =>
    let suffix := add suffix (sums j)
    addMultiples add sums j suffix (add acc suffix)

/-- Horner step: multiply the accumulated high digits by the radix,
then add the weighted points for the next digit. -/
def addColumn (zero : α) (add : α → α → α) (terms : Array (Nat × α))
    (width column : Nat) (acc : α) : α :=
  let shifted := width.repeat (fun p => add p p) acc
  addMultiples add (digitSum zero add terms width column) (2^width - 1) zero shifted

def evaluate (zero : α) (add : α → α → α) (terms : Array (Nat × α)) (width : Nat) : Nat → α → α
  | 0, acc => acc
  | n+1, acc => evaluate zero add terms width n (addColumn zero add terms width n acc)

/-- Evaluate a sum with 253-bit coefficients. The 3/6-bit choice also fixes
the addition order for representations whose coordinates are not unique. -/
def sum253 (zero : α) (add : α → α → α) (terms : Array (Nat × α)) : α :=
  let width := if terms.size < 32 then 3 else 6
  evaluate zero add terms width ((253 + width - 1) / width) zero

end Svm.Crypto.Multiscalar
