import Refinement.Serialization
import Svm.Proof.BankRecord

/-! Read an arbitrary instruction argument back at its bank key. Repeated
positions share a physical record, and the serialized privileges are precisely
the transaction privileges for that slot. -/
set_option autoImplicit false
namespace Svm.VMRefinement
open ProofVM.Abi

/-- Every in-bounds field in a stored account reads from the actual VM output. -/
theorem record_slice {out : ByteArray} {ptr : Nat} {before after : Account}
    (h : AlignedOutput.RecordResult out ptr before after) : FieldSlice out (ptr+88) after.data := by
  intro off n room
  have equal := h.read room
  simp only [loadLE_eq] at equal
  exact congrArg (BitVec.ofNat 64) equal.symm

def BankArgument (before after : SlotBank) (a : Admitted) (tx : Txn) (ix : CompiledInstr)
    (initial : TxnCtx) (input output : ByteArray) (i : Nat) : Prop :=
  let instr := tx.instrInfo a.writable ix
  let slot := slotAt instr i
  let ptr := account input i
  ∃ (key : Pubkey) (original : Account) (arg : InstrAccount),
    a.keys[slot]? = some key ∧ initial.accounts[slot]? = some original ∧
    AccountFields input ptr arg key original ∧ arg.isSigner = tx.isSigner slot ∧
    arg.isWritable = a.writable.getD slot false ∧
    (a.writable[slot]? ≠ some true → after.account key = before.account key) ∧
    (a.writable[slot]? = some true → ∃ now,
      AlignedOutput.RecordResult output ptr original now ∧ FieldSlice output (ptr+88) now.data ∧
      after.account key = now.stored?)

theorem bankArgument {before after : SlotBank} {a : Admitted} {tx : Txn} {ix : CompiledInstr}
    {initial : TxnCtx} {sr : Serialized} {output : ByteArray}
    (keys : initial.keys = a.keys)
    (layout : SerializedInput initial sr (tx.instrInfo a.writable ix))
    (bank : BankReadback before after a initial output (AlignedInput.recordOffsets (tx.instrInfo a.writable ix) sr.preLens))
    (bounded : BoundedSlots (tx.instrInfo a.writable ix)) {i : Nat} (index : i < (tx.instrInfo a.writable ix).accounts.size) :
    BankArgument before after a tx ix initial sr.buffer output i := by
  let instr := tx.instrInfo a.writable ix
  let slot := slotAt instr i
  have pos := layout.slot bounded i index
  obtain ⟨first, arg, key, original, atFirst, same, atKey, atAccount, fields⟩ :=
    layout.origin bounded _ _ pos
  rw [keys] at atKey
  have member := Array.mem_of_getElem? atFirst
  refine ⟨key, original, arg, atKey, atAccount, fields, ?_, ?_, bank.readonly _ _ atKey, ?_⟩
  · exact same ▸ tx.instrInfo_signer a.writable ix member
  · exact same ▸ tx.instrInfo_writable a.writable ix member
  · intro write
    have h := bank.writable _ _ atKey write
    rw [pos] at h
    obtain ⟨old, now, previous, record, stored⟩ := h
    obtain rfl := Option.some.inj (previous.symm.trans atAccount)
    exact ⟨now, record, record_slice record, stored⟩

end Svm.VMRefinement
