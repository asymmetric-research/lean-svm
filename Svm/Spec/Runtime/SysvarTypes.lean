import Svm.Spec.Codec

/-! Bincode sysvar layouts. Counted arrays retain their unused suffix:
`sol_get_sysvar` exposes the actual cached bytes, including padding. -/
namespace Svm
open Bytes (le zeros)
open Bincode (Codec)

structure ClockSysvar where
  slot : Nat
  epochStartTimestamp : Int64
  epoch : Nat
  leaderScheduleEpoch : Nat
  unixTimestamp : Int64

namespace ClockSysvar
def byteSize := 40
open Bincode.Codec in
def codec : Codec ClockSysvar := record do
  let slot ← field (·.slot) u64
  let epochStartTimestamp ← field (·.epochStartTimestamp) i64
  let epoch ← field (·.epoch) u64
  let leaderScheduleEpoch ← field (·.leaderScheduleEpoch) u64
  let unixTimestamp ← field (·.unixTimestamp) i64
  return { slot, epochStartTimestamp, epoch, leaderScheduleEpoch, unixTimestamp }
def decode (b : ByteArray) : Option ClockSysvar := codec.decode b
def encode (s : ClockSysvar) : ByteArray := codec.enc s
end ClockSysvar

structure RentSysvar where
  lamportsPerByteYear : Nat := 0
  /-- Preserve the IEEE-754 representation, including NaNs. -/
  exemptionThresholdBits : Nat := 0
  burnPercent : UInt8 := 0

namespace RentSysvar
def byteSize := 17
open Bincode.Codec in
def codec : Codec RentSysvar := record do
  let lamportsPerByteYear ← field (·.lamportsPerByteYear) u64
  let exemptionThresholdBits ← field (·.exemptionThresholdBits) u64
  let burnPercent ← field (·.burnPercent) byte
  return { lamportsPerByteYear, exemptionThresholdBits, burnPercent }
def decode (b : ByteArray) : Option RentSysvar := codec.decode b
def encode (s : RentSysvar) : ByteArray := codec.enc s
end RentSysvar

structure LastRestartSlot where
  slot : Nat
namespace LastRestartSlot
def byteSize := 8
open Bincode.Codec in
def codec : Codec LastRestartSlot := u64.map (⟨·⟩) (·.slot)
/-- The account must hold exactly the slot. -/
def decode (b : ByteArray) : Option LastRestartSlot := codec.decodeExact b
def encode (s : LastRestartSlot) : ByteArray := codec.enc s
end LastRestartSlot

structure CountedSysvar (α : Type) where
  entries : Array α
  trailing : ByteArray := .empty

namespace CountedSysvar
open Bincode.Codec in
/-- A `Vec` of at most `cap` entries, then whatever the account holds after it. -/
def codec (cap : Nat) (entry : Codec α) : Codec (CountedSysvar α) := record do
  let entries ← field (·.entries) (vec cap entry)
  let trailing ← field (·.trailing) rest
  return { entries, trailing }

def padded (size : Nat) (b : ByteArray) := b ++ zeros (size - b.size)
end CountedSysvar

abbrev SlotHashesSysvar := CountedSysvar (Nat × ByteArray)
namespace SlotHashesSysvar
def capacity := 512
def byteSize := 8 + 40 * capacity
open Bincode.Codec in
/-- A slot and its bank hash. -/
def codec : Codec SlotHashesSysvar := CountedSysvar.codec capacity (u64.prod (bytes 32))
def decode (b : ByteArray) : Option SlotHashesSysvar := codec.decode b
def encode (s : SlotHashesSysvar) : ByteArray := codec.enc s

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
open Bincode.Codec in
/-- A blockhash and its lamports per signature. -/
def codec : Codec RecentBlockhashes := CountedSysvar.codec capacity ((bytes 32).prod u64)
def decode (b : ByteArray) : Option RecentBlockhashes := codec.decode b
def encode (s : RecentBlockhashes) : ByteArray := codec.enc s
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
open Bincode.Codec in
/-- An epoch and its effective, activating and deactivating stake. -/
def entryCodec : Codec Epoch.Entry := record do
  let epoch ← field (·.epoch) u64
  let effective ← field (·.effective) u64
  let activating ← field (·.activating) u64
  let deactivating ← field (·.deactivating) u64
  return { epoch, effective, activating, deactivating }
def codec : Codec StakeHistory := CountedSysvar.codec capacity entryCodec
def decode (b : ByteArray) : Option StakeHistory := codec.decode b
def encode (s : StakeHistory) : ByteArray := codec.enc s
end StakeHistory
end Svm
