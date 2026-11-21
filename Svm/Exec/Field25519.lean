import Svm.Exec.Field25519.Limbs

/-! Fixed addition chains for the three exponents in Ed25519 decompression
and PDA validation. The loop stays in machine-word limbs throughout. -/
namespace Svm.Exec.Field25519
open Crypto.Ed25519 (p)

open Limbs (Fe mul)

private theorem pow_mul_mod (b e a : Nat) : (b%p)^e*a%p = b^e*a%p := by
  rw [← Nat.mod_mul_mod ((b%p)^e) a p, ← Nat.pow_mod, Nat.mod_mul_mod]

private theorem go_eq (e b acc : Nat) :
    Crypto.powMod.go p b e (acc%p) = (b^e * acc) % p := by
  induction e using Nat.strongRecOn generalizing b acc with
  | ind e ih =>
    rw [Crypto.powMod.go]
    split
    · subst e; simp
    · have lt : e/2 < e := by omega
      split
      · rename_i odd
        rw [Nat.mod_mul_mod, ih _ lt, pow_mul_mod, ← Nat.pow_two,
            ← Nat.pow_mul, Nat.mul_comm acc b, ← Nat.mul_assoc, ← Nat.pow_succ,
            show (2*(e/2)).succ = e by omega]
      · rw [ih _ lt, pow_mul_mod, ← Nat.pow_two, ← Nat.pow_mul,
            show 2*(e/2)=e by omega]

theorem powMod_val (x e : Nat) : Crypto.powMod x e p = x^e % p := by
  rw [Crypto.powMod, go_eq, Nat.mul_one, ← Nat.pow_mod]

private def squares : Nat → Fe → Fe
  | 0, a => a
  | n+1, a => squares n (mul a a)

private theorem squares_val (n : Nat) (a : Fe) :
    Limbs.repr (squares n a) = (Limbs.repr a)^(2^n) % p := by
  induction n generalizing a with
  | zero => simp [squares, Nat.mod_eq_of_lt (Limbs.repr_lt a)]
  | succ n ih =>
    rw [squares, ih, Limbs.repr_mul, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, Nat.pow_succ']

/-- The exponent index and invariant are erased; only a field element is carried. -/
structure Power (x e : Nat) where
  val : Fe
  property : Limbs.repr val = x^e % p

private def times {x m n : Nat} (a : Power x m) (b : Power x n) : Power x (m+n) :=
  ⟨mul a.val b.val, by rw [Limbs.repr_mul, a.property, b.property, Nat.mod_mul_mod,
    Nat.mul_mod_mod, Nat.pow_add]⟩

private def sq {x e : Nat} (n : Nat) (a : Power x e) : Power x (e*2^n) :=
  ⟨squares n a.val, by rw [squares_val, a.property, ← Nat.pow_mod, Nat.pow_mul]⟩

private def onePower (x : Nat) : Power x 1 :=
  ⟨Limbs.encode x, by simp [Limbs.repr_encode]⟩

/-- Shared `2^250-1` addition chain, following the repeated-square/multiply
pattern in Firedancer's `pow22523`. Return `x^11` as well for inversion. -/
private def chain (x : Nat) : Power x (2^250-1) × Power x 11 :=
  let z := onePower x
  let z2 := sq 1 z
  let z9 := times (sq 2 z2) z
  let z11 := times z9 z2
  let t5 := times (sq 1 z11) z9
  let t10 := times (sq 5 t5) t5
  let t20 := times (sq 10 t10) t10
  let t40 := times (sq 20 t20) t20
  let t50 := times (sq 10 t40) t10
  let t100 := times (sq 50 t50) t50
  let t200 := times (sq 100 t100) t100
  (times (sq 50 t200) t50, z11)

def invPower (x : Nat) : Power x (p-2) :=
  let (t,z11) := chain x
  times (sq 5 t) z11

def sqrtPower (x : Nat) : Power x ((p+3)/8) :=
  times (sq 2 (chain x).1) (sq 1 (onePower x))

def legendrePower (x : Nat) : Power x ((p-1)/2) :=
  let z2 := sq 1 (onePower x)
  times (sq 4 (chain x).1) (times (sq 1 z2) z2)

end Svm.Exec.Field25519
