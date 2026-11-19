import Refinement.BankFields
import ProofFunds.FieldRules

/-! Translate the six handlers' byte frames to account data, lengths, owners
and lamports. The record offsets always come from the opening layout. -/
set_option autoImplicit false
namespace Svm.VMRefinement
open ProofVM.Abi
open ProofVM.Examples.PToken.Any (FundsInstruction)

theorem fieldNat {b : ByteArray} {off n : Nat} (width : n ≤ 8) :
    (ProofVM.fieldAt b off n).toNat = loadLE b off n := by
  rw [ProofVM.fieldAt, BitVec.toNat_ofNat, ← loadLE_eq, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (loadLE_lt _ _ _) (Nat.pow_le_pow_right (by decide : 0 < 256) width)

private theorem bytes_of_fields {a b : ByteArray} (size : a.size = b.size)
    (same : ∀ i, i < a.size → ProofVM.fieldAt a i 1 = ProofVM.fieldAt b i 1) : a = b := by
  apply bytes_eq_of_loadLE size
  intro i hi
  rw [← fieldNat (by decide), ← fieldNat (b := b) (by decide), same i hi]

private theorem owner_slice {out : ByteArray} {ptr : Nat} {old now : Account}
    (r : AlignedOutput.RecordResult out ptr old now) : FieldSlice out (ptr+40) now.owner.bytes := by
  have parsed := r.owner
  unfold Pubkey.ofBytes? at parsed
  split at parsed
  · have bytes := congrArg Pubkey.bytes (Option.some.inj parsed)
    change out.extract (ptr+40) (ptr+72) = now.owner.bytes at bytes
    rw [← bytes]
    intro off n room
    exact congrArg (BitVec.ofNat 64) (by simpa only [← loadLE_eq] using
      (loadLE_extract out (ptr+40) (ptr+72) off n room).symm : ProofVM.loadLE out (ptr+40+off) n = _)
  · contradiction

private theorem key_eq {a b : Pubkey} (h : a.bytes = b.bytes) : a = b := by
  cases a; cases b; cases h; rfl

/-- A readback preserves each account's owner and data length, even if it
aliases a participating account. -/
theorem framed_header {op : FundsInstruction} {b out : ByteArray} {j : Nat}
    (frame : op.Frame b out) (well : WellFormed b) (endpoints : op.lastEndpoint < numAccounts b)
    (valid : j < numAccounts b) {key : Pubkey} {arg : InstrAccount} {original old now : Account}
    (opening : AccountFields b (account b j) arg key original)
    (bounded : original.data.size < 2^64)
    (r : AlignedOutput.RecordResult out (account b j) old now) :
    now.owner = original.owner ∧ now.data.size = original.data.size := by
  constructor
  · apply key_eq
    apply bytes_of_fields (now.owner.size_eq.trans original.owner.size_eq.symm)
    intro i hi
    have fits : i+1 ≤ 32 := by rw [now.owner.size_eq] at hi; omega
    rw [← owner_slice r i 1 (by rw [now.owner.size_eq]; exact fits),
      ← opening.owner i 1 (by rw [original.owner.size_eq]; exact fits), Nat.add_assoc]
    exact frame.header well endpoints valid (Or.inl ⟨by omega, by omega⟩)
  · have retained := frame.header well endpoints valid (q := 80) (w := 8) (Or.inr ⟨by decide, by decide⟩)
    have word := retained.trans opening.length
    rw [r.length, Deserialize.u64At, ← fieldNat (by decide), word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]

/-- A bystander's complete payload and lamport word are identical to their
opening values. The lamport serialization stores a 64-bit word. -/
theorem framed_bystander {op : FundsInstruction} {b out : ByteArray} {j : Nat}
    (frame : op.Frame b out) (well : WellFormed b) (endpoints : op.lastEndpoint < numAccounts b)
    (valid : j < numAccounts b) (first : account b 0 ≠ account b j)
    (last : account b op.lastEndpoint ≠ account b j)
    {key : Pubkey} {arg : InstrAccount} {original old now : Account}
    (opening : AccountFields b (account b j) arg key original)
    (bounded : original.data.size < 2^64)
    (r : AlignedOutput.RecordResult out (account b j) old now) :
    now.data = original.data ∧ now.lamports = original.lamports % 2^64 := by
  have len : (dataLen b (account b j)).toNat = original.data.size := by
    rw [dataLen, opening.length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  have room : 88 + original.data.size ≤ recordSize b (account b j) := by
    unfold recordSize accountSize
    rw [len]; omega
  have sizes := (framed_header frame well endpoints valid opening bounded r).2
  constructor
  · apply bytes_of_fields sizes
    intro i hi
    have fits : i+1 ≤ original.data.size := by omega
    rw [← record_slice r i 1 (by omega), ← opening.data i 1 fits, Nat.add_assoc]
    exact frame.other well endpoints valid first last (by omega)
  · have preserved := frame.other well endpoints valid first last (q := 72) (w := 8) (by omega)
    rw [r.lamports, Deserialize.u64At, ← fieldNat (by decide), preserved.trans opening.lamports, BitVec.toNat_ofNat]

end Svm.VMRefinement
