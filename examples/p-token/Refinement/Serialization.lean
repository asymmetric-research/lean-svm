import Refinement.Memory
import Refinement.AccountFields
import Svm.Proof.BankRecord
import Svm.Proof.AlignedInput
import ProofVM.Proof.ExecutorStart

set_option autoImplicit false

/-! Read the instruction fields in main's serializer with the same ABI reader
used by the binary proofs. One invariant covers the records, the flat memory
descriptor, and the optional account pointer table. -/
namespace Svm.VMRefinement

open Svm.Serialize Svm.AlignedInput
open ProofVM.Serialize (Laid Extends bind_eq_ok forIn_range_inv seen_start seen_set)
open ProofVM.Abi

private theorem word (n : Nat) : u64le n = ProofVM.Serialize.u64le n := storeLE_eq _ _ _ _

structure SerializedInput (t : TxnCtx) (sr : Serialized) (instr : InstrInfo) : Prop where
  well : WellFormed sr.buffer
  count : numAccounts sr.buffer = instr.accounts.size
  field : ∀ off width, off + width ≤ instr.data.size →
    ProofVM.fieldAt sr.buffer (instrOffset sr.buffer + off) width = ProofVM.fieldAt instr.data off width
  flat : sr.regions = #[FlatInput.descriptor sr.buffer.size]
  slot : BoundedSlots instr → ∀ i, i < instr.accounts.size →
    recordOffsets instr sr.preLens (slotAt instr i) = some (account sr.buffer i)
  origin : BoundedSlots instr → ∀ k ptr, recordOffsets instr sr.preLens k = some ptr → Origin t instr k ptr sr.buffer

theorem SerializedInput.aliases {t : TxnCtx} {sr : Serialized} {instr : InstrInfo}
    (h : SerializedInput t sr instr) (bounds : BoundedSlots instr) {i j : Nat}
    (hi : i < instr.accounts.size) (hj : j < instr.accounts.size) :
    account sr.buffer i = account sr.buffer j ↔ slotAt instr i = slotAt instr j := by
  have left := h.slot bounds i hi
  have right := h.slot bounds j hj
  constructor
  · intro same; rw [same] at left; exact recordOffsets_injective left right
  · intro same; rw [same, right] at left; exact (Option.some.inj left).symm

private structure Records (t : TxnCtx) (instr : InstrInfo) (i : Nat) (st : St × Array AccMeta × Array Nat × Array (Option Nat)) : Prop where
  laid : Laid instr.accounts.size i st.1.buf
  seen : ∀ k f : Nat, st.2.2.2[k]! = some f → f < i
  regions : st.1.regions = #[]
  start : st.1.regionStart = 0
  lenses : st.2.2.1.size = instr.accounts.size
  positions : BoundedSlots instr → Positions (Origin t instr) instr i (RecordCursor.before instr st.2.2.1 i) st.2.2.2 st.1.buf

private structure Footer (base data : ByteArray) (j : Nat) (s : St) : Prop where
  bytes : Extends (base ++ u64le data.size ++ data) s.buf
  size : ∃ padding, padding ≤ 7 ∧ s.buf.size = base.size + 8 + data.size + 32 + padding + 8*j
  regions : s.regions = #[]
  start : s.regionStart = 0

private theorem finish {t : TxnCtx} {n : Nat} {base : ByteArray} {instr : InstrInfo} {s : St} {j : Nat}
    (records : Laid n n base) (count : instr.accounts.size = n) (limit : n ≤ 255)
    (length : instr.data.size ≤ 2^30) (pointers : j ≤ n) (footer : Footer base instr.data j s)
    {sr : Serialized} {seen : Array (Option Nat)}
    (positions : BoundedSlots instr → Positions (Origin t instr) instr n (RecordCursor.before instr sr.preLens n) seen base)
    (buf : sr.buffer = s.buf)
    (region : sr.regions = (s.pushRegion s.regionStart (s.buf.size-s.regionStart)
      (s.buf.size-s.regionStart) true none false).regions) : SerializedInput t sr instr := by
  have sizeWord (v : Nat) : (u64le v).size = 8 := ProofVM.Serialize.size_u64le v
  have header := ((Extends.refl (base ++ u64le instr.data.size)).append instr.data).trans footer.bytes
  obtain ⟨p, hp, size⟩ := footer.size
  obtain ⟨well, num⟩ := records.wellFormed limit length header (by omega) (by omega)
  refine ⟨buf ▸ well, by rw [buf, num, count], ?_, ?_, ?_, ?_⟩
  · intro off width within
    have lenAt : instrLenOffset s.buf = base.size := by
      rw [instrLenOffset, num]
      exact (records.extend (((Extends.refl _).append _).trans header)).2.1
    rw [buf]
    have start : instrOffset s.buf = (base ++ u64le instr.data.size).size := by
      simp [instrOffset, lenAt, sizeWord]
    rw [start, footer.bytes.field _ _ (by simp only [ByteArray.size_append]; omega),
      ProofVM.Serialize.fieldAt_append_right]
  · simp [region, St.pushRegion, St.regionsEnd, footer.regions, footer.start, FlatInput.descriptor, buf]
  · intro bounds i hi
    rw [buf]
    change (RecordCursor.before instr sr.preLens instr.accounts.size).offset _ = _
    rw [count] at hi ⊢
    exact ((positions bounds).read i hi).2 s.buf (((Extends.refl _).append _).trans header)
  · intro bounds k ptr where_
    change (RecordCursor.before instr sr.preLens instr.accounts.size).offset k = some ptr at where_
    rw [count] at where_
    rw [buf]
    exact (positions bounds).origin k ptr where_ s.buf (((Extends.refl _).append _).trans header)

theorem serialized {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo} {sr : Serialized}
    (flat : cfg.vasAdjust = false) (ran : serializeParameters cfg t instr false = .ok sr)
    (size : ∀ i a, t.instrAccount? instr i = some a → a.data.size ≤ maxPermittedDataLength)
    (length : instr.data.size ≤ 2^30) : SerializedInput t sr instr := by
  change Serialize.run cfg t instr false = .ok sr at ran
  unfold Serialize.run at ran
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at ran
  split at ran
  · cases ran
  rename_i enough
  have limit : instr.accounts.size ≤ 255 := by unfold maxInstrAccounts at enough; omega
  split at ran
  · rename_i prog programKey
    obtain ⟨st, loop, rest⟩ := bind_eq_ok ran
    have records : Records t instr instr.accounts.size st := by
      refine forIn_range_inv (Records t instr) ?_ ?_ loop
      · refine ⟨by simpa [St.push, word] using Laid.start instr.accounts.size,
          fun k f h => (seen_start k f h).elim, rfl, rfl, by simp, fun _ => ?_⟩
        simpa [RecordCursor.before, St.push] using Positions.empty (Origin t instr) instr
      · intro i ⟨s, metas, lens, seen⟩ x hi ⟨laid, earlier, regions, start, lenses, positions⟩ step
        simp only [] at step
        split at step
        · rename_i first found
          cases step
          refine ⟨_, rfl, laid.push_dup_entry (earlier _ _ found) (by omega),
            fun k f hf => Nat.lt_succ_of_lt (earlier k f hf), regions, start, lenses, ?_⟩
          intro bounds
          rw [RecordCursor.before_succ]
          have keyBound : instr.accounts[i]!.indexInTxn < 256 := bounds i hi
          have atSlot : seen[slotAt instr i]! = some first := by
            simpa only [slotAt, Nat.mod_eq_of_lt keyBound] using found
          exact (positions bounds).duplicate laid atSlot (by omega) _
        · rename_i emptyKey
          split at step
          · rename_i acc found
            split at step
            · rename_i k key
              cases step
              have room : acc.data.size ≤ maxPermittedDataLength := by
                apply size i
                unfold TxnCtx.instrAccount?
                rw [getElem?_pos instr.accounts i hi, ← getElem!_pos instr.accounts i hi]; exact found
              refine ⟨_, rfl, ?_, seen_set earlier _, ?_, ?_, by simpa using lenses, ?_⟩
              · simp only [writeAccount, flat, Bool.not_false, ↓reduceIte, Bool.false_eq_true, St.push, word]
                exact laid.push_record room rfl rfl rfl rfl k.size_eq acc.owner.size_eq
                  (ProofVM.Serialize.size_u64le _) (ProofVM.Serialize.size_zeros _) (ProofVM.Serialize.size_u64le _)
              · simpa [writeAccount, flat, St.push] using regions
              · simpa [writeAccount, flat, St.push] using start
              · intro bounds
                have lt : i < lens.size := by rw [lenses]; exact hi
                have keyBound : instr.accounts[i]!.indexInTxn < 256 := bounds i hi
                have empty : seen[slotAt instr i]! = none := by simpa only [slotAt, Nat.mod_eq_of_lt keyBound] using emptyKey
                simp only [RecordCursor.before_succ, RecordCursor.before_set instr lens (Nat.le_refl i),
                  Array.getElem!_set!_self _ _ _ lt]
                rw [Nat.mod_eq_of_lt keyBound]
                apply (positions bounds).fresh laid keyBound empty
                · simp only [writeAccount, flat, Bool.not_false, ↓reduceIte, Bool.false_eq_true, St.push]
                  repeat first | exact Extends.refl _ | apply Extends.append
                · simp only [writeAccount, flat, Bool.not_false, ↓reduceIte, Bool.false_eq_true, St.push, ByteArray.size_append,
                    nextRecord, k.size_eq, acc.owner.size_eq, ProofVM.Serialize.size_byte]
                  simp only [show ∀ n, (u64le n).size = 8 from ProofVM.Serialize.size_u64le,
                    show ∀ n, (zeros n).size = n from ProofVM.Serialize.size_zeros]
                · intro tail ext
                  refine ⟨i, instr.accounts[i]!, k, acc, ?_, rfl, key, found, AccountFields.record _ _ _ ?_⟩
                  · rw [getElem?_pos instr.accounts i hi, getElem!_pos instr.accounts i hi]
                  · simp only [writeAccount, flat, Bool.not_false, ↓reduceIte, Bool.false_eq_true, St.push] at ext
                    exact (((Extends.refl _).append _).append _).trans ext
            · cases step
          · cases step
    split at rest
    · obtain ⟨last, pointers, result⟩ := bind_eq_ok rest
      cases result
      refine finish (instr := instr) records.laid rfl limit length (Nat.le_refl _) (s := last) ?_ records.positions rfl rfl
      refine forIn_range_inv (Footer st.1.buf instr.data) ?_ ?_ pointers
      · let cur := (((st.1.push (u64le instr.data.size)).push instr.data).push prog.bytes).vaddr
        refine ⟨((Extends.refl _).append _).append _, ⟨alignUp cur bpfAlignOfU128 - cur, ProofVM.Serialize.alignUp_sub_le cur, ?_⟩,
          records.regions, records.start⟩
        simp [St.push, ByteArray.size_append, prog.size_eq, show ∀ x, (u64le x).size = 8 from ProofVM.Serialize.size_u64le,
          zeros]
        exact ProofVM.Serialize.size_zeros _
      · intro j s x _ inv step
        cases step
        obtain ⟨p, hp, sz⟩ := inv.size
        exact ⟨_, rfl, inv.bytes.append _, ⟨p, hp, by
          simp only [St.push, ByteArray.size_append, sz, show ∀ x, (u64le x).size = 8 from ProofVM.Serialize.size_u64le]
          omega⟩, inv.regions, inv.start⟩
    · cases rest
      refine finish (instr := instr) (s := ((st.1.push (u64le instr.data.size)).push instr.data).push prog.bytes)
        records.laid rfl limit length (Nat.zero_le _) ?_ records.positions rfl rfl
      refine ⟨(Extends.refl _).append _, ⟨0, by decide, ?_⟩, records.regions, records.start⟩
      simp [St.push, ByteArray.size_append, prog.size_eq, show ∀ x, (u64le x).size = 8 from ProofVM.Serialize.size_u64le]
  · cases ran

end Svm.VMRefinement
