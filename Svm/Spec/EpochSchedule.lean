import Svm.Spec.Sbpf.Memory

/-! Epoch/slot conversions from Firedancer `fd_sysvar_epoch_schedule.{c,h}`. -/

namespace Svm

namespace EpochSchedule

/-- `MINIMUM_SLOTS_PER_EPOCH`. -/
def minSlotsPerEpoch : Nat := 32

def slotsPerEpoch (s : ByteArray) : Nat := loadLE s 0 8
def leaderScheduleSlotOffset (s : ByteArray) : Nat := loadLE s 8 8
def firstNormalEpoch (s : ByteArray) : Nat := loadLE s 17 8
def firstNormalSlot (s : ByteArray) : Nat := loadLE s 25 8

/-- Firedancer `fd_slot_to_epoch`: during warmup epochs double in length,
starting at 32 slots. -/
def epochOf (s : ByteArray) (slot : Nat) : Nat :=
  if slot < firstNormalSlot s then
    Nat.log2 (minSlotsPerEpoch + slot) + 1 - Nat.log2 minSlotsPerEpoch - 1
  else if slotsPerEpoch s = 0 then firstNormalEpoch s
  else firstNormalEpoch s + (slot - firstNormalSlot s) / slotsPerEpoch s

/-- Firedancer `fd_slot_to_leader_schedule_epoch`. -/
def leaderScheduleEpochOf (s : ByteArray) (slot : Nat) : Nat :=
  if slot < firstNormalSlot s then epochOf s slot + 1
  else if slotsPerEpoch s = 0 then firstNormalEpoch s
  else firstNormalEpoch s
    + (slot - firstNormalSlot s + leaderScheduleSlotOffset s) % 2 ^ 64 / slotsPerEpoch s

/-- Firedancer `fd_epoch_slot0`: the first slot of an epoch. -/
def firstSlotOf (s : ByteArray) (epoch : Nat) : Nat :=
  if epoch ≤ firstNormalEpoch s then
    min ((2 ^ epoch - 1) * minSlotsPerEpoch) (2 ^ 64 - 1)
  else min ((epoch - firstNormalEpoch s) * slotsPerEpoch s + firstNormalSlot s) (2 ^ 64 - 1)

/-- Firedancer `fd_epoch_slot_cnt`: the number of slots of an epoch. -/
def slotsIn (s : ByteArray) (epoch : Nat) : Nat :=
  if epoch < firstNormalEpoch s then
    (if epoch + 5 < 64 then 2 ^ (epoch + 5) else 2 ^ 64 - 1)
  else slotsPerEpoch s

end EpochSchedule

end Svm
