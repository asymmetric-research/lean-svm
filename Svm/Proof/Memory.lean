import Svm.Spec.Sbpf.Memory

namespace Svm

@[simp] theorem storeLE_size (b : ByteArray) (off value n : Nat) :
    (storeLE b off value n).size = b.size := by
  induction n generalizing b off value with
  | zero => rfl
  | succ n ih => simp only [storeLE, ih, ByteArray.size_set!]

private theorem getByte_eq (b : ByteArray) (i : Nat) : b.get! i = b[i]! := by
  obtain ⟨xs⟩ := b
  change xs[i]! = (ByteArray.mk xs)[i]!
  by_cases h : i < xs.size
  · rw [getElem!_pos xs i h, getElem!_pos (ByteArray.mk xs) i h]; rfl
  · rw [getElem!_neg xs i h, getElem!_neg (ByteArray.mk xs) i h]

/-- Every byte outside the written interval is preserved. -/
theorem getByte_storeLE_outside (b : ByteArray) (off value n i : Nat)
    (hout : i < off ∨ off+n ≤ i) : (storeLE b off value n).get! i = b.get! i := by
  induction n generalizing b off value with
  | zero => rfl
  | succ n ih =>
    rw [storeLE, ih _ _ _ (by omega), getByte_eq, getByte_eq]
    exact ByteArray.getElem!_set!_ne _ _ _ _ (by omega)

/-- A disjoint read returns the same value before and after a store. -/
theorem loadLE_storeLE_disjoint (b : ByteArray) (w value nw r nr : Nat)
    (hsep : r+nr ≤ w ∨ w+nw ≤ r) :
    loadLE (storeLE b w value nw) r nr = loadLE b r nr := by
  induction nr generalizing r with
  | zero => rfl
  | succ nr ih =>
    simp only [loadLE]
    rw [getByte_storeLE_outside _ _ _ _ _ (by omega), ih _ (by omega)]

/-- Reading an in-bounds little-endian write returns the original value
when the value fits in the field. -/
theorem loadLE_storeLE_self (b : ByteArray) (off value n : Nat)
    (hb : off+n ≤ b.size) (hfit : value < 256^n) :
    loadLE (storeLE b off value n) off n = value := by
  induction n generalizing b off value with
  | zero =>
    change 0 = value
    have : value < 1 := hfit
    omega
  | succ n ih =>
    have hdiv : value/256 < 256^n :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [Nat.pow_succ] using hfit)
    rw [storeLE, loadLE, getByte_storeLE_outside _ _ _ _ _ (Or.inl (by omega)),
      getByte_eq, ByteArray.getElem!_set!_self _ _ _ (by omega),
      ih _ _ _ (by rw [ByteArray.size_set!]; omega) hdiv]
    have hlo : (UInt8.ofNat (value % 256)).toNat = value % 256 := by
      change (value % 256) % 256 = value % 256
      exact Nat.mod_mod _ _
    rw [hlo, Nat.mod_add_div]

end Svm
