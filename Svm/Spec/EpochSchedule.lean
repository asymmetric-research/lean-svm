import Svm.Spec.Codec

/-! Epoch/slot conversions from Firedancer `fd_sysvar_epoch_schedule.{c,h}`. -/
namespace Svm

/-- The fields of the 33-byte bincode epoch schedule. -/
structure EpochSchedule where
  slotsPerEpoch : Nat := 0
  leaderScheduleSlotOffset : Nat := 0
  warmup : Bool := false
  firstNormalEpoch : Nat := 0
  firstNormalSlot : Nat := 0

namespace EpochSchedule

def minSlotsPerEpoch : Nat := 32
def byteSize := 33

open Bincode Codec in
/-- The fields in order, the warmup flag written with `flag`. -/
def layout (flag : Codec Bool) : Codec EpochSchedule := record do
  let slotsPerEpoch ← field (·.slotsPerEpoch) u64
  let leaderScheduleSlotOffset ← field (·.leaderScheduleSlotOffset) u64
  let warmup ← field (·.warmup) flag
  let firstNormalEpoch ← field (·.firstNormalEpoch) u64
  let firstNormalSlot ← field (·.firstNormalSlot) u64
  return { slotsPerEpoch, leaderScheduleSlotOffset, warmup, firstNormalEpoch, firstNormalSlot }

open Bincode Codec in
/-- bincode `EpochSchedule`: the warmup flag is a one-byte `bool`. -/
def codec : Codec EpochSchedule := layout bool

open Bincode Codec in
/-- The struct the syscall writes (repr(C)): the flag is padded to eight bytes. -/
def vmCodec : Codec EpochSchedule := layout (u64.map (· == 1) fun b => if b then 1 else 0)

def decode (data : ByteArray) : Option EpochSchedule := codec.decode data

def encode (s : EpochSchedule) : ByteArray := codec.enc s

def encodeVm (s : EpochSchedule) : ByteArray := vmCodec.enc s

/-- Firedancer `fd_slot_to_epoch`: warmup epochs double in length, starting at 32 slots. -/
def epochOf (schedule : EpochSchedule) (slot : Nat) : Nat :=
  if slot < schedule.firstNormalSlot then
    Nat.log2 (minSlotsPerEpoch + slot) - Nat.log2 minSlotsPerEpoch
  else if schedule.slotsPerEpoch = 0 then schedule.firstNormalEpoch
  else schedule.firstNormalEpoch + (slot - schedule.firstNormalSlot) / schedule.slotsPerEpoch

/-- Firedancer `fd_slot_to_leader_schedule_epoch`. -/
def leaderScheduleEpochOf (schedule : EpochSchedule) (slot : Nat) : Nat :=
  if slot < schedule.firstNormalSlot then schedule.epochOf slot + 1
  else if schedule.slotsPerEpoch = 0 then schedule.firstNormalEpoch
  else schedule.firstNormalEpoch +
    (slot - schedule.firstNormalSlot + schedule.leaderScheduleSlotOffset) % 2 ^ 64 / schedule.slotsPerEpoch

/-- Firedancer `fd_epoch_slot0`: the first slot of an epoch. -/
def firstSlotOf (schedule : EpochSchedule) (epoch : Nat) : Nat :=
  if epoch ≤ schedule.firstNormalEpoch then
    min ((2 ^ epoch - 1) * minSlotsPerEpoch) (2 ^ 64 - 1)
  else min ((epoch - schedule.firstNormalEpoch) * schedule.slotsPerEpoch + schedule.firstNormalSlot) (2 ^ 64 - 1)

/-- Firedancer `fd_epoch_slot_cnt`: the number of slots of an epoch. -/
def slotsIn (schedule : EpochSchedule) (epoch : Nat) : Nat :=
  if epoch < schedule.firstNormalEpoch then
    (if epoch + 5 < 64 then 2 ^ (epoch + 5) else 2 ^ 64 - 1)
  else schedule.slotsPerEpoch

end EpochSchedule
end Svm
