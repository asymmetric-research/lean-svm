import Svm.Proof.AlignedSlots
import ProofVM.Proof.SerializeLayout

set_option autoImplicit false

/-! One invariant relates three different indices in the aligned ABI: an
instruction position, its physical transaction slot, and its offset in memory. -/
namespace Svm.VMRefinement

open AlignedInput
open ProofVM.Serialize (Laid Extends)
open ProofVM.Abi

def slotAt (instr : InstrInfo) (i : Nat) := instr.accounts[i]!.indexInTxn

def BoundedSlots (instr : InstrInfo) := ∀ i, i < instr.accounts.size → slotAt instr i < 256

structure Positions (record : Nat → Nat → ByteArray → Prop) (instr : InstrInfo) (i : Nat) (c : RecordCursor) (seen : Array (Option Nat)) (b : ByteArray) : Prop where
  next : c.next = b.size
  size : seen.size = 256
  index : ∀ k, (seen[k]!).isSome = c.seen.contains k
  first : ∀ k f, seen[k]! = some f → f < i ∧ slotAt instr f = k
  read : ∀ j, j < i → c.seen.contains (slotAt instr j) = true ∧
    ∀ tail, Extends b tail → c.offset (slotAt instr j) = some (account tail j)
  origin : ∀ k start, c.offset k = some start → ∀ tail, Extends b tail → record k start tail

theorem Positions.empty (record : Nat → Nat → ByteArray → Prop) (instr : InstrInfo) :
    Positions record instr 0 {} (Array.replicate 256 none) (Serialize.u64le instr.accounts.size) := by
  refine ⟨rfl, by simp, ?_, ?_, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ h => by cases h⟩
  · intro k; by_cases h : k < 256
    · rw [getElem!_pos _ _ (by simpa using h)]; simp
    · rw [getElem!_neg _ _ (by simpa using h)]; change false = (#[] : Array Nat).contains k; simp
  · intro k f h; exact (ProofVM.Serialize.seen_start k f h).elim

theorem Positions.duplicate {record : Nat → Nat → ByteArray → Prop} {instr : InstrInfo} {n i f : Nat} {c : RecordCursor} {seen : Array (Option Nat)}
    {b : ByteArray} (pos : Positions record instr i c seen b) (laid : Laid n i b)
    (found : seen[slotAt instr i]! = some f) (limit : i ≤ 255) (len : Nat) :
    Positions record instr (i+1) (c.advance (slotAt instr i) len) seen
      (b ++ (ByteArray.mk #[UInt8.ofNat f] ++ Serialize.zeros 7)) := by
  have ⟨earlier, atFirst⟩ := pos.first _ _ found
  have was : c.seen.contains (slotAt instr i) = true := (pos.index (slotAt instr i)).symm.trans (by rw [found]; rfl)
  have advance : c.advance (slotAt instr i) len = {c with next := c.next + 8} := by simp only [RecordCursor.advance, was, ite_true]
  rw [advance]
  refine ⟨by simp [pos.next, ByteArray.size_append, show (Serialize.zeros 7).size = 7 from rfl],
    pos.size, pos.index, fun key first h => ⟨Nat.lt_succ_of_lt (pos.first _ _ h).1, (pos.first _ _ h).2⟩, ?_,
    fun k start hs tail ext => pos.origin k start hs tail (((Extends.refl _).append _).trans ext)⟩
  intro j hj
  by_cases eq : j = i
  · subst j
    refine ⟨was, ?_⟩
    intro tail ext
    have extendsBase := ((Extends.refl b).append _).trans ext
    have atHead : entry tail i = b.size := (laid.extend extendsBase).2.1
    have mark : ProofVM.u8At tail b.size = BitVec.ofNat 64 (UInt8.ofNat f).toNat := by
      rw [← ByteArray.append_assoc] at ext
      exact ((Extends.refl _).append _ |>.trans ext |>.field_new 1 (show 1 ≤ (ByteArray.mk #[UInt8.ofNat f]).size from Nat.le_refl _)).trans (ProofVM.Serialize.fieldAt_byte _)
    have small : (UInt8.ofNat f).toNat = f := by rw [UInt8.toNat_ofNat']; omega
    rw [small] at mark
    have noFull : ¬ notDup tail (entry tail i) := by
      rw [notDup, atHead, mark]; intro e
      have hv := congrArg BitVec.toNat e
      change f % 2^64 = 255 at hv; omega
    have marker : dupIndex tail (entry tail i) = f := by
      rw [dupIndex, atHead, mark, BitVec.toNat_ofNat]; omega
    rw [account_dup noFull (marker ▸ earlier), marker, ← atFirst]
    exact (pos.read f earlier).2 tail extendsBase
  · have h := pos.read j (by omega)
    exact ⟨h.1, fun tail ext => h.2 tail (((Extends.refl _).append _).trans ext)⟩

/-- A fresh record starts at the cursor. Its marker is already present in
the header prefix, so arbitrary appended bytes cannot change its identity. -/
theorem Positions.fresh {record : Nat → Nat → ByteArray → Prop} {instr : InstrInfo} {n i len : Nat} {c : RecordCursor}
    {seen : Array (Option Nat)} {b after : ByteArray} (pos : Positions record instr i c seen b) (laid : Laid n i b)
    (bound : slotAt instr i < 256) (absent : seen[slotAt instr i]! = none)
    (marker : Extends (b ++ ByteArray.mk #[0xff]) after) (size : after.size = nextRecord b.size len)
    (freshRecord : ∀ tail, Extends after tail → record (slotAt instr i) b.size tail) :
    Positions record instr (i+1) (c.advance (slotAt instr i) len) (seen.set! (slotAt instr i) (some i)) after := by
  have fresh : c.seen.contains (slotAt instr i) = false := (pos.index (slotAt instr i)).symm.trans (by rw [absent]; rfl)
  have room : (slotAt instr i) < seen.size := pos.size ▸ bound
  simp only [RecordCursor.advance, fresh, Bool.false_eq_true, ite_false]
  refine ⟨by rw [pos.next, size], by simpa using pos.size, ?_, ?_, ?_, ?_⟩
  · intro key; by_cases eq : (slotAt instr i) = key
    · subst key; rw [Array.getElem!_set!_self _ _ _ room]; simp
    · rw [Array.getElem!_set!_ne _ _ _ _ eq, pos.index]
      simp [Ne.symm eq]
  · intro key first found; by_cases eq : (slotAt instr i) = key
    · subst key; rw [Array.getElem!_set!_self _ _ _ room] at found
      cases found; exact ⟨by omega, rfl⟩
    · rw [Array.getElem!_set!_ne _ _ _ _ eq] at found
      obtain ⟨earlier, atSlot⟩ := pos.first _ _ found
      exact ⟨by omega, atSlot⟩
  · intro j hj
    by_cases eq : j = i
    · subst j
      refine ⟨by simp, ?_⟩
      intro tail ext
      have head := marker.trans ext
      have base := ((Extends.refl b).append _).trans head
      have start := (laid.extend base).2.1
      have full : notDup tail (entry tail i) := by
        rw [notDup, start]
        exact head.field_new 1 (by decide)
      simp [account_notDup full, start, pos.next]
    · have old := pos.read j (by omega)
      have ne : slotAt instr j ≠ (slotAt instr i) := by intro same; rw [same, fresh] at old; exact Bool.noConfusion old.1
      refine ⟨?_, ?_⟩
      · change (c.seen.push _).contains _ = true
        rw [Array.contains_push, old.1]; rfl
      · intro tail ext
        change (if slotAt instr j = slotAt instr i then _ else _) = _
        rw [ite_eq_right ne]
        exact old.2 tail (((Extends.refl _).append _).trans (marker.trans ext))
  · intro k start atSlot tail ext
    change (if k = slotAt instr i then some c.next else c.offset k) = some start at atSlot
    split at atSlot
    · rename_i eq; cases eq; cases atSlot
      exact pos.next ▸ freshRecord tail ext
    · exact pos.origin k start atSlot tail (((Extends.refl _).append _).trans (marker.trans ext))

end Svm.VMRefinement
