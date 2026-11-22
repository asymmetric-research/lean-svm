import Svm.Spec.Bytes

/-! Bincode sysvar layouts. Counted arrays retain their unused suffix:
`sol_get_sysvar` exposes the actual cached bytes, including padding. -/
namespace Svm
open Bytes (le zeros)

structure ClockSysvar where
  slot : Nat
  epochStartTimestamp : Int64
  epoch : Nat
  leaderScheduleEpoch : Nat
  unixTimestamp : Int64

namespace ClockSysvar
def byteSize := 40
def decode (b : ByteArray) : Option ClockSysvar := do
  guard (b.size ≥ byteSize)
  return ⟨loadLE b 0 8, (loadLE64 b 8 8).toInt64, loadLE b 16 8, loadLE b 24 8, (loadLE64 b 32 8).toInt64⟩
def encode (s : ClockSysvar) :=
  le 8 s.slot ++ le 8 s.epochStartTimestamp.toUInt64.toNat ++ le 8 s.epoch ++
    le 8 s.leaderScheduleEpoch ++ le 8 s.unixTimestamp.toUInt64.toNat
end ClockSysvar

structure RentSysvar where
  lamportsPerByteYear : Nat := 0
  /-- Preserve the IEEE-754 representation, including NaNs. -/
  exemptionThresholdBits : Nat := 0
  burnPercent : UInt8 := 0

namespace RentSysvar
def byteSize := 17
def decode (b : ByteArray) : Option RentSysvar := do
  guard (b.size ≥ byteSize)
  return ⟨loadLE b 0 8, loadLE b 8 8, b.get! 16⟩
def encode (s : RentSysvar) := (le 8 s.lamportsPerByteYear ++ le 8 s.exemptionThresholdBits).push s.burnPercent
end RentSysvar

structure LastRestartSlot where
  slot : Nat
namespace LastRestartSlot
def byteSize := 8
def decode (b : ByteArray) : Option LastRestartSlot := do
  guard (b.size == byteSize)
  return ⟨loadLE b 0 8⟩
def encode (s : LastRestartSlot) := le 8 s.slot
end LastRestartSlot

structure CountedSysvar (α : Type) where
  entries : Array α
  trailing : ByteArray := .empty

namespace CountedSysvar
def decode (cap width : Nat) (read : ByteArray → Nat → α) (b : ByteArray) : Option (CountedSysvar α) := do
  guard (b.size ≥ 8)
  let n := loadLE b 0 8
  let stop := 8 + n * width
  guard (n ≤ cap && stop ≤ b.size)
  return ⟨(Array.range n).map fun i => read b (8 + width*i), b.extract stop b.size⟩

def encode (write : α → ByteArray) (s : CountedSysvar α) :=
  s.entries.foldl (init := le 8 s.entries.size) (fun b e => b ++ write e) ++ s.trailing

def padded (size : Nat) (b : ByteArray) := b ++ zeros (size - b.size)
end CountedSysvar

abbrev SlotHashesSysvar := CountedSysvar (Nat × ByteArray)
namespace SlotHashesSysvar
def capacity := 512
def byteSize := 8 + 40 * capacity
def decode := CountedSysvar.decode capacity 40 fun b off => (loadLE b off 8, b.extract (off+8) (off+40))
def encode : SlotHashesSysvar → ByteArray := CountedSysvar.encode fun (slot, hash) => le 8 slot ++ hash

/-- Update or prepend the parent's hash without normalizing unused account bytes. -/
def record (s : SlotHashesSysvar) (slot : Nat) (hash : ByteArray) : SlotHashesSysvar :=
  match s.entries.findIdx? (·.1 == slot) with
  | some i => {s with entries := s.entries.modify i fun (k,h) => (k, hash.copySlice 0 h 0 32)}
  | none =>
    let base := (s.entries[0]?.map Prod.snd).getD (s.trailing.extract 8 40)
    let keep := min s.entries.size (capacity - 1)
    ⟨#[(slot, hash.copySlice 0 base 0 32)] ++ s.entries.extract 0 keep,
     if keep = s.entries.size then s.trailing.extract 40 s.trailing.size else s.trailing⟩
end SlotHashesSysvar

abbrev RecentBlockhashes := CountedSysvar (ByteArray × Nat)
namespace RecentBlockhashes
def capacity := 150
def byteSize := 8 + 40 * capacity
def decode := CountedSysvar.decode capacity 40 fun b off => (b.extract off (off+32), loadLE b (off+32) 8)
def encode : RecentBlockhashes → ByteArray := CountedSysvar.encode fun (hash, fee) => hash ++ le 8 fee
def ofQueue (q : Array (ByteArray × Nat)) : ByteArray :=
  let entries := (Array.range (min q.size capacity)).map fun i => q[q.size-1-i]!
  CountedSysvar.padded byteSize (encode ⟨entries, .empty⟩)
end RecentBlockhashes

namespace Epoch
structure Status where
  effective : Nat := 0
  activating : Nat := 0
  deactivating : Nat := 0
  deriving Inhabited, BEq
structure Entry extends Status where
  epoch : Nat
  deriving Inhabited
end Epoch

abbrev StakeHistory := CountedSysvar Epoch.Entry
namespace StakeHistory
def capacity := 512
def byteSize := 8 + 32 * capacity
def decode : ByteArray → Option StakeHistory := CountedSysvar.decode capacity 32 fun b off =>
  ⟨⟨loadLE b (off+8) 8, loadLE b (off+16) 8, loadLE b (off+24) 8⟩, loadLE b off 8⟩
def encode : StakeHistory → ByteArray := CountedSysvar.encode fun e =>
  le 8 e.epoch ++ le 8 e.effective ++ le 8 e.activating ++ le 8 e.deactivating
end StakeHistory
end Svm
