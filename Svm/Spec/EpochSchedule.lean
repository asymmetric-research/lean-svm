import Svm.Spec.Sbpf.Memory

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

def valid (data : ByteArray) : Bool := data.size ≥ byteSize && (data.get! 16).toNat ≤ 1

def decode (data : ByteArray) : Option EpochSchedule := do
  guard (valid data)
  return { slotsPerEpoch := loadLE data 0 8, leaderScheduleSlotOffset := loadLE data 8 8
           warmup := data.get! 16 == 1, firstNormalEpoch := loadLE data 17 8
           firstNormalSlot := loadLE data 25 8 }

private def encodeWithFlagWidth (s : EpochSchedule) (width : Nat) : ByteArray :=
  Bytes.le 8 s.slotsPerEpoch ++ Bytes.le 8 s.leaderScheduleSlotOffset ++
    Bytes.le width (if s.warmup then 1 else 0) ++ Bytes.le 8 s.firstNormalEpoch ++ Bytes.le 8 s.firstNormalSlot

def encode (s : EpochSchedule) := encodeWithFlagWidth s 1

/-- The syscall's repr(C) struct pads the one-byte warmup flag to eight bytes. -/
def encodeVm (s : EpochSchedule) := encodeWithFlagWidth s 8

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
