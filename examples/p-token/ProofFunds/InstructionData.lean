import Svm.Proof.SerializeLayout

/-! Relate the instruction fields a program reads after its last ABI account
record to the data the transaction actually submitted. Account records can
repeat and the serializer can append a table of direct account pointers. -/
namespace Svm.Abi

structure InstructionFields (buffer data : ByteArray) : Prop where
  length : (instrLen buffer).toNat = data.size
  read : ∀ off width, off + width ≤ data.size →
    fieldAt buffer (instrOffset buffer + off) width = fieldAt data off width

end Svm.Abi

namespace Svm.Serialize
open Abi

private theorem fields_after_records {n : Nat} {recordsBuf data out : ByteArray}
    (layout : Laid n n recordsBuf) (count : numAccounts out = n) (small : data.size < 2^64)
    (bytes : Extends (recordsBuf ++ u64le data.size ++ data) out) : InstructionFields out data := by
  have header := ((Extends.refl (recordsBuf ++ u64le data.size)).append data).trans bytes
  have records := ((Extends.refl recordsBuf).append (u64le data.size)).trans header
  have last : instrLenOffset out = recordsBuf.size := by
    rw [instrLenOffset, count]
    exact (layout.extend records).2.1
  constructor
  · change (fieldAt out (instrLenOffset out) 8).toNat = data.size
    rw [last, header.field_new 8 (by simp), fieldAt_u64le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  · intro off width room
    have start : instrOffset out = (recordsBuf ++ u64le data.size).size := by simp [instrOffset, last]
    rw [start, bytes.field _ _ (by simp only [ByteArray.size_append] at *; omega), fieldAt_append_right]

/-- All in-bounds instruction fields survive aligned, copied serialization.
The ptoken branch's loop invariant locates the end of the accounts. For the
footer the prefix invariant includes the instruction bytes as well as their
length. -/
theorem instructionFields {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo} {sr : Serialized}
    (copied : cfg.vasAdjust = false ∨ cfg.directMapping = false)
    (serialized : serializeParameters cfg t instr false = .ok sr)
    (sizes : ∀ i acc, t.instrAccount? instr i = some acc → acc.data.size ≤ maxPermittedDataLength)
    (length : instr.data.size ≤ 2^30) : InstructionFields sr.buffer instr.data := by
  have count := (run_layout copied serialized sizes length).2
  change run cfg t instr false = .ok sr at serialized
  unfold run at serialized
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at serialized
  split at serialized
  · cases serialized
  · rename_i allowed
    have limit : instr.accounts.size ≤ 255 := by unfold maxInstrAccounts at allowed; omega
    split at serialized
    · obtain ⟨st, loop, footer⟩ := bind_eq_ok serialized
      have entries : LoopInv instr.accounts.size instr.accounts.size st := by
        refine forIn_range_inv (LoopInv instr.accounts.size) ?_ ?_ loop
        · refine ⟨?_, fun k first seen => absurd seen (seen_start k first)⟩
          show Laid _ 0 (ByteArray.empty ++ u64le _)
          rw [ByteArray.empty_append]
          exact Laid.start _
        · intro i ⟨s, metas, lens, seen⟩ x hi ⟨laid, earlier⟩ step
          simp only [] at step
          split at step
          · rename_i first found
            cases step
            exact ⟨_, rfl, laid.push_dup_entry (earlier _ _ found) (by omega),
              fun k f found => Nat.lt_succ_of_lt (earlier k f found)⟩
          · split at step
            · rename_i acc found
              split at step
              · rename_i k _
                cases step
                refine ⟨_, rfl, ?_, seen_set earlier _⟩
                have size := sizes i acc (by rw [instrAccount?_of_lt t hi]; exact found)
                simp only [buf_push, writeAccount_buf _ _ _ _ _ copied]
                exact laid.push_record size rfl rfl rfl (size_zeros 4) k.size_eq
                  acc.owner.size_eq (size_u64le _) (size_zeros _) (size_u64le _)
              · cases step
            · cases step
      apply fields_after_records entries.laid count (by omega)
      split at footer
      · obtain ⟨last, pointers, ret⟩ := bind_eq_ok footer
        cases ret
        let bytes := st.1.buf ++ u64le instr.data.size ++ instr.data
        change Extends bytes last.buf
        refine forIn_range_inv (fun _ (s : St) => Extends bytes s.buf) ?_ ?_ pointers
        · exact ((Extends.refl _).append _).append _
        · intro j s x _ ext step
          cases step
          exact ⟨_, rfl, ext.append _⟩
      · cases footer
        exact (Extends.refl _).append _
    · cases serialized

end Svm.Serialize
