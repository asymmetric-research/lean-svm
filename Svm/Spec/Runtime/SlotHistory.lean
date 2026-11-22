import Svm.Spec.Bytes

namespace Svm

/-- Bincode `SlotHistory`: a BitVec (optional packed u64 words and bit length),
the next slot, and any unused account bytes. -/
structure SlotHistory where
  bits : Option ByteArray
  bitLength : Nat
  nextSlot : Nat
  trailing : ByteArray := .empty

namespace SlotHistory
open Bytes (zeros le)
def maxEntries := 1024 * 1024
def words := maxEntries / 64
def byteSize := 25 + 8 * words

def decode (b : ByteArray) : Option SlotHistory := do
  guard (b.size ≥ 17)
  let (bits, off) ← match b.get! 0 with
    | 0 => pure (none, 1)
    | 1 => do
      let endBits := 9 + 8 * loadLE b 1 8
      guard (endBits + 16 ≤ b.size)
      pure (some (b.extract 9 endBits), endBits)
    | _ => none
  return ⟨bits, loadLE b off 8, loadLE b (off+8) 8, b.extract (off+16) b.size⟩

def encode (s : SlotHistory) : ByteArray :=
  let head := match s.bits with
    | none => ByteArray.mk #[0]
    | some bits => ByteArray.mk #[1] ++ le 8 (bits.size / 8) ++ bits
  head ++ le 8 s.bitLength ++ le 8 s.nextSlot ++ s.trailing

def fresh : SlotHistory := ⟨some ((zeros (8*words)).set! 0 1), maxEntries, 1, .empty⟩

private def setBit (bits : ByteArray) (slot : Nat) (value : Bool) :=
  let i := slot / 8 % bits.size
  let mask := UInt8.ofNat (2 ^ (slot % 8))
  bits.set! i (if value then bits.get! i ||| mask else bits.get! i &&& ~~~mask)

def record (s : SlotHistory) (slot : Nat) : Option SlotHistory := do
  let (s, bits) ← match s.bits with
    | some bits => pure (s, bits)
    | none => do
      guard (17 + s.trailing.size ≥ byteSize)
      pure (⟨none, maxEntries, 0, s.trailing.extract (byteSize-17) s.trailing.size⟩, zeros (8*words))
  if bits.isEmpty then return s
  let bits := if slot - s.nextSlot ≥ maxEntries then zeros bits.size
    else (List.range (slot-s.nextSlot)).foldl (fun b i => setBit b (s.nextSlot+i) false) bits
  return {s with bits := some (setBit bits slot true), nextSlot := (slot+1) % 2^64}
end SlotHistory
end Svm
