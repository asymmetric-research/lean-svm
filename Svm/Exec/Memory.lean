import Svm.Spec.Sbpf.Memory
import Svm.Exec.CompileForExec

namespace Svm

/-- `loadLE` in 64-bit arithmetic; exact for `n ≤ 8`. -/
def readWord (b : ByteArray) (off : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => (b.get! off).toUInt64 + 256 * readWord b (off + 1) n

/-- `storeLE` of a machine word. -/
def writeWord (b : ByteArray) (off : Nat) (v : UInt64) : Nat → ByteArray
  | 0 => b
  | n + 1 => writeWord (b.set! off v.toUInt8) (off + 1) (v >>> 8) n

@[csimp] theorem loadLE64_eq_readWord : @loadLE64 = @readWord := by
  funext b off n
  symm
  unfold loadLE64
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp [readWord, loadLE, ih, UInt64.ofNat_add, UInt64.ofNat_mul]

@[csimp] theorem storeLE64_eq_writeWord : @storeLE64 = @writeWord := by
  funext b off v n
  symm
  unfold storeLE64
  induction n generalizing b off v with
  | zero => rfl
  | succ n ih =>
    have low : v.toUInt8 = UInt8.ofNat (v.toNat % 256) := UInt8.toNat_inj.mp (by simp)
    have high : (v >>> 8).toNat = v.toNat / 256 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      rfl
    rw [writeWord, storeLE, ih, low, high]

/-- A recursive fallback that does not call the compiler-replaced `loadLE`. -/
def loadLEWide (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b.get! off).toNat + 256 * loadLEWide b (off + 1) n

def loadLEFast (b : ByteArray) (off n : Nat) : Nat :=
  if n ≤ 8 then (loadLE64 b off n).toNat else loadLEWide b off n

theorem loadLEWide_eq (b : ByteArray) (off n : Nat) : loadLEWide b off n = loadLE b off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp [loadLEWide, loadLE, ih]

@[csimp] theorem loadLE_eq_loadLEFast : @loadLE = @loadLEFast := by
  funext b off n
  unfold loadLEFast
  split
  · exact (loadLE64_toNat b off n (by assumption)).symm
  · exact (loadLEWide_eq b off n).symm

namespace Memory

/-- Copy `b` into region `r` at `off`, written out per region so that the
buffer is updated in place when `m` is not shared (`copyInto_eq`). -/
def copyInto (m : Memory) (r : RegionId) (off : Nat) (b : ByteArray) : Memory :=
  match r with
  | .unmapped | .rodata => m
  | .stack => { m with stack := b.copySlice 0 m.stack off b.size }
  | .heap => { m with heap := b.copySlice 0 m.heap off b.size }
  | .input i => { m with input := m.input.modify i fun x => { x with data := b.copySlice 0 x.data off b.size } }

theorem copyInto_eq (m : Memory) (r : RegionId) (off : Nat) (b : ByteArray) :
    m.copyInto r off b = m.setBytes r (b.copySlice 0 (m.bytes r) off b.size) := by
  cases r with
  | input i =>
    simp only [copyInto, setBytes, bytes]
    congr 1
    apply Array.ext (by simp)
    intro j hj _
    simp only [Array.getElem_modify]
    split
    · next h =>
      subst h
      have hi : i < m.input.size := by simpa using hj
      simp [Array.getElem?_eq_getElem hi]
    · rfl
  | _ => rfl

/-- Little-endian store of the low `n` bytes of `v`. -/
def storeFast (m : Memory) (l : Loc) (n : Nat) (v : U64) : Memory :=
  -- Written out per region (it is `m.setBytes r (storeLE (m.bytes r) ..)`)
  -- so that the buffer is updated in place when `m` is not shared.
  match l.region with
  | .unmapped | .rodata => m
  | .stack => { m with stack := storeLE64 m.stack l.off v n }
  | .heap => { m with heap := storeLE64 m.heap l.off v n }
  | .input i =>
    { m with input := m.input.modify i fun x => { x with data := storeLE64 x.data l.off v n } }

@[csimp] theorem store_eq_storeFast : @store = @storeFast := by
  funext m l n v
  cases l with | mk r off =>
    cases r <;> try rfl
    simp only [store, storeFast, setBytes, bytes]
    congr 1
    apply Array.ext (by simp)
    intro j hj _
    simp only [Array.getElem_modify]
    split
    · next h =>
        subst h
        simp [Array.getElem?_eq_getElem (by simpa using hj)]
    · rfl

end Memory

compile_for_exec Memory.load as loadAt

end Svm
