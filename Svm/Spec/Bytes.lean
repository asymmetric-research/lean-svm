import Svm.Spec.Basic

/-! Fixed-width little-endian fields and unsigned 64-bit size arithmetic. -/
namespace Svm

/-- Little-endian load of `n` bytes at `off`. -/
def loadLE (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b.get! off).toNat + 256 * loadLE b (off + 1) n

/-- All of `b` as a big-endian integer. -/
def beNat (b : ByteArray) : Nat := b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- A load narrowed to a VM register. -/
def loadLE64 (b : ByteArray) (off n : Nat) : UInt64 := UInt64.ofNat (loadLE b off n)

theorem loadLE_lt (b : ByteArray) (off n : Nat) : loadLE b off n < 256 ^ n := by
  induction n generalizing off with
  | zero => simp [loadLE]
  | succ n ih =>
    have h := ih (off + 1)
    have hb := (b.get! off).toNat_lt
    simp only [loadLE, Nat.pow_succ]
    omega

theorem loadLE64_toNat (b : ByteArray) (off n : Nat) (hn : n ≤ 8) :
    (loadLE64 b off n).toNat = loadLE b off n := by
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_lt_of_le (loadLE_lt b off n) (Nat.pow_le_pow_right (by decide : 0 < 256) hn)

/-- Little-endian store of the low `n` bytes of `v` at `off`. -/
def storeLE (b : ByteArray) (off : Nat) (v : Nat) : Nat → ByteArray
  | 0 => b
  | n + 1 => storeLE (b.set! off (UInt8.ofNat (v % 256))) (off + 1) (v / 256) n

@[simp] theorem storeLE_size (b : ByteArray) (off value n : Nat) :
    (storeLE b off value n).size = b.size := by
  induction n generalizing b off value with
  | zero => rfl
  | succ n ih => simp only [storeLE, ih, ByteArray.size_set!]

namespace Bytes

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

theorem size_mk (xs : Array UInt8) : (ByteArray.mk xs).size = xs.size := rfl

/-- Bytes past the end read as zeros, as appended zeros do. -/
theorem loadLE_append_zeros (b : ByteArray) (k p n : Nat) : loadLE (b ++ zeros k) p n = loadLE b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [loadLE, ih]
    congr 2
    show (b ++ zeros k).data[p]! = b.data[p]!
    rw [ByteArray.data_append]
    by_cases h : p < b.data.size
    · rw [getElem!_pos _ p (by rw [Array.size_append]; omega), getElem!_pos _ p h, Array.getElem_append_left h]
    · rw [getElem!_neg b.data p h]
      by_cases h' : p < (b.data ++ (zeros k).data).size
      · rw [getElem!_pos _ p h', Array.getElem_append_right (by omega)]
        simp [zeros]
        rfl
      · rw [getElem!_neg _ p h']

/-- Round a byte count up to a multiple of the (positive) alignment. -/
def alignUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- `value` in `width` bytes, least significant first; higher bytes are dropped. -/
def le (width value : Nat) : ByteArray := storeLE (zeros width) 0 value width

/-- `value` in `width` bytes, most significant first; higher bytes are dropped. -/
def be (width value : Nat) : ByteArray := ⟨(le width value).data.reverse⟩

/-- `value` in `width` bytes, big-endian if `big`, else little-endian. -/
def encodeNat (big : Bool) (width value : Nat) : ByteArray :=
  if big then be width value else le width value

/-- All of `b` as an integer, big-endian if `big`, else little-endian. -/
def decodeNat (big : Bool) (b : ByteArray) : Nat :=
  if big then beNat b else loadLE b 0 b.size

abbrev u64le := le 8

def u64Max : Nat := 2 ^ 64 - 1
def satAdd (a b : Nat) : Nat := min (a + b) u64Max
def satMul (a b : Nat) : Nat := min (a * b) u64Max

end Bytes
end Svm
