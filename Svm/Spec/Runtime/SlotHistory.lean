import Svm.Spec.Codec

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

open Bincode Codec in
/-- The words of the `BitVec` as bytes, its bit length, the next slot, then
the account's unused bytes. -/
def codec : Codec SlotHistory := record do
  let bits ← field (·.bits) (option (sized u64 8))
  let bitLength ← field (·.bitLength) u64
  let nextSlot ← field (·.nextSlot) u64
  let trailing ← field (·.trailing) rest
  return { bits, bitLength, nextSlot, trailing }

def decode (b : ByteArray) : Option SlotHistory := codec.decode b

def encode (s : SlotHistory) : ByteArray := codec.enc s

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
