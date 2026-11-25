import Svm.Spec.Crypto.Ed25519

/-! Twelve radix-2^22 digits. A product column and its folded high column
fit in UInt64: `B^12 = 2^264 = 512*p + 9728`. Bounds on `Word` are
inclusive and erased. As in Firedancer's `R52x5/Canon` proof, the carry
identity and the bound for its next consumer are separate obligations.
Here the radix is chosen for scalar `UInt64` multiplication in Lean.
Only exporting a field element needs a canonical representative. -/
namespace Svm.Exec.Field25519.Limbs
open Crypto.Ed25519 (p)

private abbrev B := 2^22
private abbrev C := 9728
private abbrev T := 2*B-1
private abbrev R := 12*T*T
private abbrev U := R+C*R
private abbrev H := 2^42-1

structure Word (bound : Nat) where
  word : UInt64
  le : word.toNat ≤ bound

private abbrev Word.v (a : Word m) := a.word.toNat

@[inline] private def Word.widen (a : Word m) (h : m ≤ n) : Word n := ⟨a.word, Nat.le_trans a.le h⟩
@[inline] private def lit (n : Nat) (h : n < 2^64 := by decide) : Word n :=
  ⟨n.toUInt64, by simp [Nat.mod_eq_of_lt h]⟩

@[inline] private def plus (a : Word m) (b : Word n) (h : m+n < 2^64 := by decide) : Word (m+n) :=
  ⟨a.word+b.word, by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := a.le; have := b.le; omega)]
                     exact Nat.add_le_add a.le b.le⟩
@[inline] private def prod (a : Word m) (b : Word n) (h : m*n < 2^64 := by decide) : Word (m*n) :=
  ⟨a.word*b.word, by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul a.le b.le) h)]
                     exact Nat.mul_le_mul a.le b.le⟩

private theorem plus_v (a : Word m) (b : Word n) (h) : (plus a b h).v = a.v+b.v :=
  UInt64.toNat_add .. |>.trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add a.le b.le) h))
private theorem prod_v (a : Word m) (b : Word n) (h) : (prod a b h).v = a.v*b.v :=
  UInt64.toNat_mul .. |>.trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul a.le b.le) h))
private theorem widen_v (a : Word m) (h : m ≤ n) : (a.widen h).v = a.v := rfl
private theorem lit_v (n : Nat) (h) : (lit n h).v = n := by simp [Word.v, lit, Nat.mod_eq_of_lt h]

structure Digits (bound : Nat) where
  d0 : Word bound
  d1 : Word bound
  d2 : Word bound
  d3 : Word bound
  d4 : Word bound
  d5 : Word bound
  d6 : Word bound
  d7 : Word bound
  d8 : Word bound
  d9 : Word bound
  d10 : Word bound
  d11 : Word bound

abbrev Fe := Digits T

-- Unroll the fixed-size dot products. These macros only generate ordinary
-- Lean terms; the polynomial identity below checks the actual indexing.
open Lean in
private meta def digit (a : TSyntax `term) (i : Nat) : MacroM (TSyntax `term) :=
  `($a.$(mkIdent (Name.mkSimple s!"d{i}")))

open Lean in
scoped macro "radixValue% " a:ident : term => do
  let mut e ← `(0)
  for i in [:12] do
    let x ← digit a i
    e ← `($e + $(quote (2^(22*i))) * Word.v $x)
  return e

def value (a : Digits m) : Nat := radixValue% a
private theorem value_eq (a : Digits m) : value a = radixValue% a := rfl

open Lean in
scoped macro "columns% " first:num a:ident b:ident : term => do
  let mut ds := #[]
  for k in [first.getNat:first.getNat+12] do
    let mut s ← `(lit 0)
    for i in [:12] do
      if i ≤ k && k-i < 12 then
        let x ← digit a i
        let y ← digit b (k-i)
        s ← `(plus $s (prod $x $y))
    ds := ds.push (← `(Word.widen $s (by decide)))
  `(⟨$ds,*⟩)

@[inline] private def low (a b : Fe) : Digits R := columns% 0 a b
@[inline] private def high (a b : Fe) : Digits R := columns% 12 a b

set_option maxHeartbeats 3000000 in
private theorem product_split (a b : Fe) :
    value (low a b) + B^12 * value (high a b) = value a * value b := by
  simp only [value_eq, low, high, widen_v, plus_v, prod_v, lit_v, Nat.zero_add, Nat.mul_zero, Nat.add_zero, B]
  grind only

open Lean in
scoped macro "zipDigits% " f:term:max a:ident b:ident : term => do
  let mut ds := #[]
  for i in [:12] do ds := ds.push (← `($f $(← digit a i) $(← digit b i)))
  `(⟨$ds,*⟩)

@[inline] private def combine (a b : Word R) : Word U := plus a (prod (lit C) b)
@[inline] private def folded (a b : Digits R) : Digits U := zipDigits% combine a b

private theorem value_folded (a b : Digits R) : value (folded a b) = value a + C*value b := by
  simp only [value_eq, folded, combine, plus_v, prod_v, lit_v, C]
  omega

private theorem folded_mod (lo hi : Nat) : (lo + C*hi)%p = (lo + B^12*hi)%p := by
  rw [show (B^12 : Nat) = C + p*512 by decide, Nat.add_mul, ← Nat.add_assoc,
      Nat.mul_assoc, Nat.add_mul_mod_self_left]

private structure Split (n : Nat) where
  lo : Word (B-1)
  hi : Word H
  eqn : lo.v + B*hi.v = n

@[inline] private def splitWord (a : Word U) (c : Word H) : Split (a.v + c.v) :=
  let s := plus a c
  let lo := s.word &&& 4194303
  let hi := s.word >>> 22
  have hl : lo.toNat = (a.v+c.v)%B := by
    rw [UInt64.toNat_and, show (4194303 : UInt64).toNat = 2^22-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, ← plus_v a c (by decide)]
  have hh : hi.toNat = (a.v+c.v)/B := by
    rw [UInt64.toNat_shiftRight, show (22 : UInt64).toNat % 64 = 22 by decide,
      Nat.shiftRight_eq_div_pow, ← plus_v a c (by decide)]
  ⟨⟨lo, by rw [hl]; dsimp [B]; omega⟩,
   ⟨hi, by rw [hh]; have := a.le; have := c.le; dsimp [Word.v, B, C, R, T, U, H] at *; omega⟩,
    by change lo.toNat + B*hi.toNat = _; rw [hl, hh, Nat.mod_add_div]⟩

private structure Passed (n : Nat) where
  low : Digits (B-1)
  carry : Word H
  eqn : value low + B^12*carry.v = n

open Lean in
scoped macro "pass% " a:ident : term => do
  let mut binds := #[]
  let mut parts := #[]
  let mut c ← `(lit 0 |>.widen (by decide : 0 ≤ H))
  for i in [:12] do
    let s := mkIdent (Name.mkSimple s!"s{i}")
    binds := binds.push (s, ← `(splitWord $(← digit a i) $c))
    parts := parts.push (← `(Split.lo $s))
    c ← `(Split.hi $s)
  let mut e ← `(⟨⟨$parts,*⟩, $c, by simp only [value_eq, B, widen_v, lit_v, Nat.add_zero] at *; omega⟩)
  for (s,rhs) in binds.reverse do
    e ← `(let $s := $rhs; have := Split.eqn $s; $e)
  return e

@[inline] private def pass (a : Digits U) : Passed (value a) := pass% a

/-- `C * carry` fits in three digits. Adding those digits to the low
part gives loose limbs < 2B, ready for the next multiplication. -/
@[inline] private def slice (x : UInt64) (s : Nat) (_hs : s < 64 := by decide) : Word (B-1) :=
  ⟨(x >>> s.toUInt64) &&& 4194303, by
    rw [UInt64.toNat_and, show (4194303 : UInt64).toNat = 2^22-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    dsimp [B]; omega⟩

private theorem slice_v (x : UInt64) (s h) : (slice x s h).v = x.toNat / 2^s % B := by
  simp only [slice, Word.v, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    show (4194303 : UInt64).toNat = 2^22-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show s < 2^64 by omega), Nat.shiftRight_eq_div_pow]

@[inline] private def refold (a : Digits (B-1)) (c : Word H) : Fe :=
  let x := prod (lit C) c
  ⟨(plus a.d0 (slice x.word 0)).widen (by decide), (plus a.d1 (slice x.word 22)).widen (by decide),
   (plus a.d2 (slice x.word 44)).widen (by decide), a.d3.widen (by decide), a.d4.widen (by decide),
   a.d5.widen (by decide), a.d6.widen (by decide), a.d7.widen (by decide), a.d8.widen (by decide),
   a.d9.widen (by decide), a.d10.widen (by decide), a.d11.widen (by decide)⟩

private theorem value_refold (a : Digits (B-1)) (c : Word H) :
    value (refold a c) = value a + C*c.v := by
  simp only [value_eq, refold, widen_v, plus_v, slice_v]
  have hx := prod_v (lit C) c (by decide)
  rw [lit_v] at hx
  change (prod (lit C) c).word.toNat = _ at hx
  rw [hx]
  have := c.le
  dsimp only [Word.v, B, C, H] at *
  simp only [Nat.pow_zero, Nat.div_one, Nat.mod_eq_sub_mul_div]
  simp only [Nat.div_div_eq_div_mul]
  omega

@[inline] private def normalize (a : Digits U) : Fe :=
  let s := pass a
  refold s.low s.carry

private theorem normalize_mod (a : Digits U) : value (normalize a) % p = value a % p := by
  unfold normalize
  rw [value_refold, folded_mod, Passed.eqn]

def mul (a b : Fe) : Fe := normalize (folded (low a b) (high a b))

theorem mul_mod (a b : Fe) : value (mul a b) % p = value a * value b % p := by
  unfold mul
  rw [normalize_mod, value_folded, folded_mod, product_split]

def repr (a : Fe) := value a % p
theorem repr_lt (a : Fe) : repr a < p := Nat.mod_lt _ (by decide)
theorem repr_mul (a b : Fe) : repr (mul a b) = repr a * repr b % p := by
  simp only [repr, mul_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]

private def part (n i : Nat) : Word T := (slice (n >>> (22*i)).toUInt64 0).widen (by decide)
private theorem part_v (n i : Nat) : (part n i).v = n / 2^(22*i) % B := by
  simp only [part, widen_v, slice_v, Nat.pow_zero, Nat.div_one, UInt64.toNat_ofNat',
    Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (by decide : B ∣ 2^64)]

open Lean in
scoped macro "digitsOf% " n:ident : term => do
  let mut ds := #[]
  for i in [:12] do ds := ds.push (← `(part $n $(quote i)))
  `(⟨$ds,*⟩)

private def unpack (n : Nat) : Fe := digitsOf% n
private theorem value_unpack (n : Nat) (hn : n < p) : value (unpack n) = n := by
  simp only [value_eq, unpack, part_v, B, p] at *
  omega

def encode (n : Nat) := unpack (n % p)
theorem repr_encode (n : Nat) : repr (encode n) = n%p := by
  rw [encode, repr, value_unpack _ (Nat.mod_lt _ (by decide)), Nat.mod_mod]

@[inline] private def sumWord (a b : Word T) : Word U := (plus a b).widen (by decide)
@[inline] private def sumRaw (a b : Fe) : Digits U := zipDigits% sumWord a b
def add (a b : Fe) : Fe := normalize (sumRaw a b)
theorem repr_add (a b : Fe) : repr (add a b) = (repr a + repr b)%p := by
  have h : value (sumRaw a b) = value a + value b := by
    simp only [value_eq, sumRaw, sumWord, widen_v, plus_v]; omega
  simp only [repr, add, normalize_mod, h, Nat.mod_add_mod, Nat.add_mod_mod]

@[inline] private def diffWord (bias : Nat) (a b : Word T)
    (hb : T ≤ bias := by decide) (hu : T+bias ≤ U := by decide)
    (hw : T+bias < 2^64 := by decide) : Word U :=
  let x := plus a (lit bias (by omega)) hw
  have hx : x.v = a.v+bias := by rw [plus_v, lit_v]
  have hl : b.word ≤ x.word := UInt64.le_iff_toNat_le.mpr (by change b.v ≤ x.v; rw [hx]; exact Nat.le_trans b.le (by omega))
  ⟨x.word-b.word, by rw [UInt64.toNat_sub_of_le _ _ hl]; change x.v-b.v ≤ U
                     rw [hx]; have : a.v ≤ T := a.le; omega⟩

private theorem diffWord_v (bias : Nat) (a b : Word T)
    (hb : T ≤ bias := by decide) (hu : T+bias ≤ U := by decide) (hw : T+bias < 2^64 := by decide) :
    (diffWord bias a b hb hu hw).v + b.v = a.v + bias := by
  have : (plus a (lit bias (by omega)) hw).v = a.v + bias := by rw [plus_v, lit_v]
  have h := b.le
  have hl : b.word ≤ (plus a (lit bias (by omega)) hw).word :=
    UInt64.le_iff_toNat_le.mpr (by change b.v ≤ (plus a (lit bias _) hw).v; rw [this]; exact Nat.le_trans h (by omega))
  change ((plus a (lit bias _) hw).word - b.word).toNat + b.v = _
  rw [UInt64.toNat_sub_of_le _ _ hl, Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp hl)]
  exact this

open Lean in
scoped macro "difference% " a:ident b:ident : term => do
  let mut ds := #[]
  for i in [:12] do
    let bias ← if i == 0 then `(3*(B-C)) else `(3*(B-1))
    ds := ds.push (← `(diffWord $bias $(← digit a i) $(← digit b i)))
  `(⟨$ds,*⟩)

/-- Add `3*(B^12-C)` digitwise before subtracting. Each bias exceeds the
largest loose input digit, so unsigned subtraction cannot borrow. -/
@[inline] private def diffRaw (a b : Fe) : Digits U := difference% a b
def sub (a b : Fe) : Fe := normalize (diffRaw a b)

theorem repr_sub (a b : Fe) : repr (sub a b) = (repr a + p - repr b)%p := by
  have h : value (diffRaw a b) + value b = value a + 3*(B^12-C) := by
    have := diffWord_v (3*(B-C)) a.d0 b.d0
    have := diffWord_v (3*(B-1)) a.d1 b.d1
    have := diffWord_v (3*(B-1)) a.d2 b.d2
    have := diffWord_v (3*(B-1)) a.d3 b.d3
    have := diffWord_v (3*(B-1)) a.d4 b.d4
    have := diffWord_v (3*(B-1)) a.d5 b.d5
    have := diffWord_v (3*(B-1)) a.d6 b.d6
    have := diffWord_v (3*(B-1)) a.d7 b.d7
    have := diffWord_v (3*(B-1)) a.d8 b.d8
    have := diffWord_v (3*(B-1)) a.d9 b.d9
    have := diffWord_v (3*(B-1)) a.d10 b.d10
    have := diffWord_v (3*(B-1)) a.d11 b.d11
    simp only [value_eq, diffRaw, B, C] at *; omega
  rw [sub, repr, normalize_mod]
  dsimp only [repr, B, C, p] at *
  omega

end Svm.Exec.Field25519.Limbs
