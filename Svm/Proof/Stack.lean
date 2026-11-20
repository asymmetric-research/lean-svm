import Svm.Proof.Memory
import Svm.Spec.Sbpf.Vm

/-! Scratch stack effects in the sBPF memory model. A local can alias another
local only through its physical byte interval. Stack stores cannot change
transaction input, heap, rodata or the allocation counter. -/
namespace Svm.Memory

/-- Every location outside the stack is unchanged, and the stack keeps its
original size. This frame makes no assumptions about its prior contents. -/
structure StackOnly (before after : Memory) : Prop where
  frame : after = {before with stack := after.stack}
  size : after.stack.size = before.stack.size

theorem StackOnly.refl (m : Memory) : StackOnly m m := ⟨rfl, rfl⟩

theorem StackOnly.store {before m : Memory} (h : StackOnly before m) (off n : Nat) (v : U64) :
    StackOnly before (m.store ⟨.stack, off⟩ n v) := by
  refine ⟨?_, ?_⟩
  · exact congrArg (fun x : Memory => {x with stack := storeLE64 m.stack off v n}) h.frame
  · simpa only [Memory.store, Memory.setBytes, Memory.bytes, storeLE64_eq_storeLE, storeLE_size] using h.size

theorem StackOnly.input {before after : Memory} (h : StackOnly before after) : after.input = before.input := by
  have eq := congrArg Memory.input h.frame
  exact eq

theorem StackOnly.resizeDelta {before after : Memory} (h : StackOnly before after) : after.resizeDelta = before.resizeDelta := by
  have eq := congrArg Memory.resizeDelta h.frame
  exact eq

/-- An in-bounds access in the first 4 KiB stack frame translates identically
with contiguous or gapped sBPF stacks. -/
theorem translate_first_stack (m : Memory) (cfg : MemCfg) (off n : Nat) (write : Bool)
    (first : off < 4096) (room : off+n ≤ m.stack.size) :
    m.translate cfg (stackRegionStart + UInt64.ofNat off) n write = some ⟨.stack, off⟩ := by
  obtain ⟨region, low⟩ := address_parts 2 off (by decide) (by omega)
  change ((stackRegionStart + UInt64.ofNat off) >>> 32).toNat = 2 at region
  change ((stackRegionStart + UInt64.ofNat off) &&& 0xffffffff).toNat = off at low
  have fit : n ≤ m.stack.size - off := by omega
  cases gaps : cfg.stackGaps <;> simp [translate, -UInt64.toNat_shiftRight, -UInt64.toNat_and, region, low,
    gaps, Nat.div_eq_of_lt first, Nat.mod_eq_of_lt first, Nat.min_eq_left (by omega : off ≤ m.stack.size), fit]

/-- A complete eight-byte value stored at a physical stack offset. -/
def StackWord (m : Memory) (off : Nat) (v : U64) : Prop := m.load ⟨.stack, off⟩ 8 = v

theorem stackWord_store (m : Memory) (off : Nat) (v : U64) (room : off+8 ≤ m.stack.size) :
    (m.store ⟨.stack, off⟩ 8 v).StackWord off v := by
  simp [StackWord, Memory.store, setBytes, bytes, load, loadLE64_eq_ofNat, storeLE64_eq_storeLE,
    loadLE_storeLE_self _ _ _ _ room v.toNat_lt]

theorem StackWord.store_away {m : Memory} {off : Nat} {value : U64} (word : m.StackWord off value)
    (w n : Nat) (v : U64) (apart : off+8 ≤ w ∨ w+n ≤ off) : (m.store ⟨.stack,w⟩ n v).StackWord off value :=
  (load_store_disjoint (w := ⟨.stack,w⟩) (r := ⟨.stack,off⟩) (Or.inr apart)).trans word

theorem StackWord.read {m : Memory} {off : Nat} {v : U64} (word : m.StackWord off v)
    (cfg : MemCfg) (first : off < 4096) (room : off+8 ≤ m.stack.size) :
    m.read? cfg (stackRegionStart + UInt64.ofNat off) 8 = some v := by
  simp only [read?, translate_first_stack _ _ _ _ _ first room, Option.map_some]
  exact congrArg some word

end Svm.Memory

/-- The loader installs the version's initial frame pointer in register ten. -/
theorem Svm.Program.initState_framePointer (p : Program) (cu : Nat) (mem : Memory) (r2 : U64) :
    (p.initState cu mem r2).getReg 10 = stackRegionStart +
      UInt64.ofNat (if p.version.manualStackFrameBump then stackMax else stackFrameSize) := by
  let regs := ((Vector.replicate 16 (0 : U64)).set 1 inputRegionStart).set 2 r2
  change (regs.set 10 _)[10] = _
  exact Vector.getElem_set_self (by decide)
