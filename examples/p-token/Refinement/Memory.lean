import Svm.Proof.Memory
import ProofVM.Spec.Sbpf.Vm

set_option autoImplicit false

/-! The word-optimized runtime and the bitvector proof VM resolve addresses
to the same buffers. The correspondence preserves allocation state, byte
ranges, permissions and the physical index of every account region. -/

namespace Svm.VMRefinement

def input (r : InputRegion) : ProofVM.InputRegion :=
  ⟨r.vaddrOffset, r.data, r.addressSpaceReserved, r.writable, r.hostBase⟩

def memory (m : Memory) : ProofVM.Memory :=
  ⟨m.rodata, m.stack, m.heap, m.input.map input, m.resizeDelta⟩

def config (c : MemCfg) : ProofVM.MemCfg := ⟨c.lowerRodata, c.stackGaps, c.vasAdjust⟩

def region : RegionId → ProofVM.RegionId
  | .unmapped => .unmapped
  | .rodata => .rodata
  | .stack => .stack
  | .heap => .heap
  | .input i => .input i

def location (l : Loc) : ProofVM.Loc := ⟨region l.region, l.off⟩

theorem bytes (m : Memory) (rid : RegionId) :
    (memory m).bytes (region rid) = m.bytes rid := by
  cases rid <;> first | rfl | skip
  simp [Memory.bytes, ProofVM.Memory.bytes, region, memory, Function.comp_def, input]

theorem inputIdx (m : Memory) (off : Nat) : (memory m).inputIdx off = m.inputIdx off := by
  simp [memory, ProofVM.Memory.inputIdx, Memory.inputIdx, Array.findIdx?_map, Function.comp_def, input]
  rfl

theorem high (v : UInt64) : (v >>> 32).toNat = v.toBitVec.toNat / 2^32 := by
  rw [UInt64.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow ..
theorem low (v : UInt64) : (v &&& 0xffffffff).toNat = v.toBitVec.toNat % 2^32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

private theorem map_if (P : Prop) [Decidable P] (x y : Option Loc) :
    (if P then x else y).map location = (if P then x.map location else y.map location) := by
  split <;> rfl

theorem translate (m : Memory) (c : MemCfg) (v : U64) (n : Nat) (write : Bool) :
    (m.translate c v n write).map location = (memory m).translate (config c) v.toBitVec n write := by
  unfold Memory.translate ProofVM.Memory.translate
  rw [high, low]
  simp only [config, inputIdx]
  generalize v.toBitVec.toNat / 2^32 = seg
  rcases seg with _ | _ | _ | _ | _ | seg
  all_goals simp only [map_if, Option.map_some, Option.map_none, location, region, memory, Array.getElem?_map]
  all_goals try rfl
  case succ.succ.succ.succ.zero =>
    cases m.input[m.inputIdx (v.toBitVec.toNat % 2^32)]? <;> simp [map_if, location, region, input]

/-- Growth reserves the same bytes in the same physical region and consumes
the same transaction-wide resize budget in both machines. -/
theorem grow (m : Memory) (c : MemCfg) (v : U64) (n : Nat) :
    memory (m.growForWrite c v n) = (memory m).growForWrite (config c) v.toBitVec n := by
  have seg : v >>> 32 ≠ 4 ↔ v.toBitVec.toNat / 2^32 ≠ 4 := by
    rw [← high]; exact not_congr UInt64.toNat_inj.symm
  unfold Memory.growForWrite ProofVM.Memory.growForWrite
  simp only [config, seg, low, inputIdx]
  simp only [memory, Array.getElem?_map, show ProofVM.accSzMax = accSzMax from rfl,
    show ProofVM.maxAccountDataGrowthPerTxn = maxAccountDataGrowthPerTxn from rfl]
  split <;> try rfl
  cases atRegion : m.input[m.inputIdx (v.toBitVec.toNat % 2^32)]? with
  | none => rfl
  | some r =>
    simp only [Option.map_some, input]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    simp [Array.set!, Array.map_setIfInBounds, input]

theorem loadLE_eq (b : ByteArray) (off n : Nat) : loadLE b off n = ProofVM.loadLE b off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp only [loadLE, ProofVM.loadLE, ih]

theorem storeLE_eq (b : ByteArray) (off v n : Nat) :
    storeLE b off v n = ProofVM.storeLE b off v n := by
  induction n generalizing b off v with
  | zero => rfl
  | succ n ih => simp only [storeLE, ProofVM.storeLE, ih]

theorem load (m : Memory) (l : Loc) (n : Nat) :
    (m.load l n).toBitVec = (memory m).load (location l) n := by
  unfold Memory.load ProofVM.Memory.load
  rw [loadLE64_eq_ofNat, show (location l).region = region l.region from rfl, bytes, loadLE_eq]
  rfl

private theorem modify_input (xs : Array InputRegion) (i : Nat) (f : InputRegion → InputRegion)
    (g : ProofVM.InputRegion → ProofVM.InputRegion) (same : ∀ x, input (f x) = g (input x)) :
    (xs.modify i f).map input = (xs.map input).modify i g := by
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_map, Array.getElem?_modify]
  split <;> cases xs[j]? <;> simp [same]

theorem setBytes (m : Memory) (r : RegionId) (b : ByteArray) :
    memory (m.setBytes r b) = (memory m).setBytes (region r) b := by
  cases r <;> first | rfl | skip
  simp only [Memory.setBytes, ProofVM.Memory.setBytes, memory, region, ProofVM.Memory.mk.injEq, and_true, true_and]
  exact modify_input _ _ _ _ (fun _ => rfl)

theorem store (m : Memory) (l : Loc) (n : Nat) (v : U64) :
    memory (m.store l n v) = (memory m).store (location l) n v.toBitVec := by
  have eq : m.store l n v = m.setBytes l.region (storeLE (m.bytes l.region) l.off v.toNat n) := by
    obtain ⟨rid, off⟩ := l
    cases rid with
    | unmapped | rodata => rfl
    | stack | heap => simp only [Memory.store, Memory.setBytes, Memory.bytes, storeLE64_eq_storeLE]
    | input i =>
      simp only [Memory.store, Memory.setBytes, Memory.bytes, storeLE64_eq_storeLE, Memory.mk.injEq,
        true_and, and_true]
      apply Array.ext_getElem?
      intro j
      simp only [Array.getElem?_modify]
      split
      · subst j
        cases m.input[i]? <;> rfl
      · rfl
  rw [eq, setBytes]
  unfold ProofVM.Memory.store
  rw [show (location l).region = region l.region from rfl, bytes, storeLE_eq]
  rfl

end Svm.VMRefinement
