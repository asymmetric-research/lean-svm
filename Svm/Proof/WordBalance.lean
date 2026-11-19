/-! Exact changes to unsigned word balances, expressed in natural numbers.
The hypotheses separate checks made by an instruction from bounds supplied by
an inventory. The results apply to any word width, including the bitvectors
underlying Lean's machine integers. -/
namespace Svm.WordBalance

variable {w : Nat} {source destination supply amount : BitVec w}

/-- An unsigned sum that compares at least as large as its first operand fits. -/
theorem add_fits_of_le_sum {x y : BitVec w} (checked : x ≤ x + y) :
    x.toNat + y.toNat < 2^w := by
  apply Nat.lt_of_not_ge
  intro overflow
  have xBound := x.isLt
  have yBound := y.isLt
  rw [BitVec.le_def, BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega),
    Nat.mod_eq_of_lt (by omega)] at checked
  omega

/-- For distinct holdings sharing a bounded total, a funded transfer debits
and credits exactly the same amount. -/
theorem transfer (funded : amount ≤ source) (bounded : source.toNat + destination.toNat < 2^w) :
    (source - amount).toNat + amount.toNat = source.toNat ∧
    (destination + amount).toNat = destination.toNat + amount.toNat := by
  have enough := BitVec.le_def.mp funded
  exact ⟨by rw [BitVec.toNat_sub_of_le funded]; omega, BitVec.toNat_add_of_lt (by omega)⟩

/-- A holder covered by issued supply can redeem a funded quantity from both. -/
theorem burn (covered : source ≤ supply) (funded : amount ≤ source) :
    (source - amount).toNat + amount.toNat = source.toNat ∧
    (supply - amount).toNat + amount.toNat = supply.toNat := by
  have fromSupply := BitVec.le_trans funded covered
  exact ⟨by rw [BitVec.toNat_sub_of_le funded]; exact Nat.sub_add_cancel (BitVec.le_def.mp funded),
    by rw [BitVec.toNat_sub_of_le fromSupply]; exact Nat.sub_add_cancel (BitVec.le_def.mp fromSupply)⟩

/-- Room to issue the requested quantity also gives the recipient room for it. -/
theorem mint (covered : destination ≤ supply) (fits : supply.toNat + amount.toNat < 2^w) :
    (destination + amount).toNat = destination.toNat + amount.toNat ∧
    (supply + amount).toNat = supply.toNat + amount.toNat := by
  have bound := BitVec.le_def.mp covered
  exact ⟨BitVec.toNat_add_of_lt (by omega), BitVec.toNat_add_of_lt fits⟩

end Svm.WordBalance
