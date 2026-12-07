/-! Canonical residues for the prime fields used by the SVM. -/
namespace Svm.Crypto

/-- Binary modular exponentiation, also used with runtime moduli. -/
abbrev powMod := Nat.powMod

/-- A residue modulo `p`, represented by its unique value below `p`. -/
structure Fp (p : Nat) extends Fin p deriving DecidableEq, BEq

namespace Fp

/-- Reduce an integer supplied by a formula or a permissive decoder. -/
def reduce (p : Nat) [NeZero p] (n : Nat) : Fp p := ⟨Fin.ofNat p n⟩

/-- Decode a canonical representative, rejecting out-of-range wire values. -/
def ofCanonical? (p n : Nat) : Option (Fp p) :=
  if h : n < p then some ⟨⟨n, h⟩⟩ else none

instance [NeZero p] : OfNat (Fp p) n := ⟨reduce p n⟩
instance [NeZero p] : Inhabited (Fp p) := ⟨0⟩
instance : Add (Fp p) := ⟨fun a b => ⟨a.toFin + b.toFin⟩⟩
instance : Sub (Fp p) := ⟨fun a b => ⟨a.toFin - b.toFin⟩⟩
instance : Neg (Fp p) := ⟨fun a => ⟨-a.toFin⟩⟩
instance : Mul (Fp p) := ⟨fun a b => ⟨a.toFin * b.toFin⟩⟩
instance : NatPow (Fp p) := ⟨fun a e => ⟨a.toFin ^ e⟩⟩

/-- Fermat inversion for prime `p`, with inverse of zero defined as zero.
In characteristic two every element is its own inverse. -/
instance : Inv (Fp p) := ⟨fun a => if p = 2 then a else a ^ (p - 2)⟩

/-- Square root for primes congruent to 3 modulo 4. -/
def sqrt3Mod4 (a : Fp p) : Option (Fp p) :=
  let x := a ^ ((p + 1) / 4)
  if x * x == a then some x else none

def isLargest (a : Fp p) : Bool := a.val > (p - 1) / 2

@[ext] theorem ext {a b : Fp p} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr 1; exact Fin.ext h

theorem val_sub (a b : Fp p) : (a - b).val = (a.val + p - b.val) % p := by
  change (p - b.val + a.val) % p = _
  rw [Nat.add_sub_assoc (Nat.le_of_lt b.isLt), Nat.add_comm]

end Fp
end Svm.Crypto
