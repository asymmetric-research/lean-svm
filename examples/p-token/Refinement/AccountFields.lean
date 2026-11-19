import Refinement.Offsets
import Svm.Proof.AlignedInput

/-! Interpret the fields read by a binary at a resolved account record in
terms of the actual transaction account and its first instruction argument. -/
set_option autoImplicit false

namespace Svm.VMRefinement
open ProofVM.Serialize (Extends)
open Svm.Serialize

def FieldSlice (b : ByteArray) (start : Nat) (data : ByteArray) : Prop :=
  ∀ off n, off+n ≤ data.size → ProofVM.fieldAt b (start+off) n = ProofVM.fieldAt data off n

private theorem slice {pre data tail : ByteArray} (ext : Extends (pre ++ data) tail) :
    FieldSlice tail pre.size data := by
  intro off n room
  rw [ext.field _ _ (by simp only [ByteArray.size_append]; omega), ProofVM.Serialize.fieldAt_append_right]

structure AccountFields (b : ByteArray) (ptr : Nat) (arg : InstrAccount) (key : Pubkey) (a : Account) : Prop where
  signer : ProofVM.u8At b (ptr+1) = if arg.isSigner then 1 else 0
  writable : ProofVM.u8At b (ptr+2) = if arg.isWritable then 1 else 0
  executable : ProofVM.u8At b (ptr+3) = if a.executable then 1 else 0
  keyBytes : FieldSlice b (ptr+8) key.bytes
  owner : FieldSlice b (ptr+40) a.owner.bytes
  lamports : ProofVM.u64At b (ptr+72) = BitVec.ofNat 64 a.lamports
  length : ProofVM.u64At b (ptr+80) = BitVec.ofNat 64 a.data.size
  data : FieldSlice b (ptr+88) a.data

/-- For duplicate arguments the runtime uses the privileges of the first
record for that slot. Top-level arguments for the same slot share flags. -/
def Origin (t : TxnCtx) (instr : InstrInfo) (slot ptr : Nat) (b : ByteArray) : Prop :=
  ∃ (i : Nat) (arg : InstrAccount) (key : Pubkey) (a : Account), instr.accounts[i]? = some arg ∧ arg.indexInTxn = slot ∧
    t.keys[slot]? = some key ∧ t.accounts[slot]? = some a ∧ AccountFields b ptr arg key a

private def flag (v : Bool) : ByteArray := ⟨#[if v then 1 else 0]⟩

private theorem flagRead {pre tail : ByteArray} (v : Bool) (ext : Extends (pre ++ flag v) tail) :
    ProofVM.u8At tail pre.size = if v then 1 else 0 := by
  have h := ext.field_new 1 (show 1 ≤ (flag v).size from Nat.le_refl _)
  cases v <;> exact h

theorem AccountFields.record {b tail : ByteArray} (arg : InstrAccount) (key : Pubkey) (a : Account)
    (ext : Extends (b ++ ByteArray.mk #[0xff] ++ flag arg.isSigner ++ flag arg.isWritable ++ flag a.executable ++
      zeros 4 ++ key.bytes ++ a.owner.bytes ++ u64le a.lamports ++ u64le a.data.size ++ a.data) tail) :
    AccountFields tail b.size arg key a := by
  have retract {x y z : ByteArray} (h : Extends (x ++ y) z) : Extends x z := ((Extends.refl _).append _).trans h
  have eLength := retract ext
  have eLamports := retract eLength
  have eOwner := retract eLamports
  have eKey := retract eOwner
  have pad := retract eKey
  have executable := retract pad
  have writable := retract executable
  have signer := retract writable
  have sz (v : Bool) : (flag v).size = 1 := rfl
  have wordSize (n : Nat) : (u64le n).size = 8 := ProofVM.Serialize.size_u64le n
  have lamportRead := eLamports.field_new 8 (Nat.le_of_eq (wordSize _).symm)
  have lengthRead := eLength.field_new 8 (Nat.le_of_eq (wordSize _).symm)
  have wordRead (n : Nat) : ProofVM.fieldAt (u64le n) 0 8 = BitVec.ofNat 64 n :=
    ProofVM.Serialize.fieldAt_u64le n
  constructor
  · simpa only [ByteArray.size_append, ProofVM.Serialize.size_byte] using flagRead _ signer
  · simpa only [ByteArray.size_append, ProofVM.Serialize.size_byte, sz, Nat.add_assoc] using flagRead _ writable
  · simpa only [ByteArray.size_append, ProofVM.Serialize.size_byte, sz, Nat.add_assoc] using flagRead _ executable
  · simpa only [ByteArray.size_append, ProofVM.Serialize.size_byte, sz, show (zeros 4).size = 4 from rfl, Nat.add_assoc]
      using slice eKey
  · simpa only [ByteArray.size_append, ProofVM.Serialize.size_byte, sz, show (zeros 4).size = 4 from rfl,
      key.size_eq, Nat.add_assoc] using slice eOwner
  · simpa only [ByteArray.size_append, ProofVM.Serialize.size_byte, sz, show (zeros 4).size = 4 from rfl,
      key.size_eq, a.owner.size_eq, Nat.add_assoc] using lamportRead.trans (wordRead a.lamports)
  · simpa only [ByteArray.size_append, ProofVM.Serialize.size_byte, sz, show (zeros 4).size = 4 from rfl,
      key.size_eq, a.owner.size_eq, wordSize, Nat.add_assoc] using lengthRead.trans (wordRead a.data.size)
  · simpa only [ByteArray.size_append, ProofVM.Serialize.size_byte, sz, show (zeros 4).size = 4 from rfl,
      key.size_eq, a.owner.size_eq, wordSize, Nat.add_assoc] using slice ext

end Svm.VMRefinement
