import Svm.Spec.Runtime.Ids
import Svm.Spec.Runtime.SysvarTypes
import Svm.Spec.Runtime.EpochRewardsSysvar
import Svm.Spec.EpochSchedule

/-!
# Sysvar cache

Models: Firedancer `fd_sysvar_cache_restore_one`, `fd_sysvar_obj_restore`
and the per-sysvar validators (`src/flamenco/runtime/sysvar/`).
Agave: `program-runtime/src/sysvar_cache.rs`.

Programs see a sysvar only through this cache.  An account at a sysvar
address enters the cache if it has lamports; its data is truncated to the
sysvar's maximum serialized size and must pass a structural check, else
the sysvar counts as absent.  `sol_get_sysvar` serves the truncated data,
which is the encoding of the decoded value (`SysvarCache.byId_eq`).
-/

namespace Svm

/-- A sysvar decoded from the start of its account, and the bytes it was
decoded from: what `sol_get_sysvar` serves. -/
structure Restored (α : Type) where
  value : α
  data : ByteArray

/-- The sysvar `decode` reads from the first `size` bytes of `data`. -/
def Restored.of (decode : ByteArray → Option α) (size : Nat) (data : ByteArray) : Option (Restored α) :=
  let d := data.extract 0 size
  (decode d).map (⟨·, d⟩)

/-- Restored sysvars; `none` means absent or invalid. -/
structure SysvarCache where
  clockEntry : Option (Restored ClockSysvar) := none
  epochScheduleEntry : Option (Restored EpochSchedule) := none
  epochRewardsEntry : Option (Restored EpochRewardsSysvar) := none
  rentEntry : Option (Restored RentSysvar) := none
  slotHashesEntry : Option (Restored SlotHashesSysvar) := none
  stakeHistoryEntry : Option (Restored StakeHistory) := none
  lastRestartSlotEntry : Option (Restored LastRestartSlot) := none
  recentBlockhashesEntry : Option (Restored RecentBlockhashes) := none

namespace SysvarCache

/-! The values programs read. -/

def clock (c : SysvarCache) : Option ClockSysvar := c.clockEntry.map (·.value)
def epochSchedule (c : SysvarCache) : Option EpochSchedule := c.epochScheduleEntry.map (·.value)
def epochRewards (c : SysvarCache) : Option EpochRewardsSysvar := c.epochRewardsEntry.map (·.value)
def rent (c : SysvarCache) : Option RentSysvar := c.rentEntry.map (·.value)
def slotHashes (c : SysvarCache) : Option SlotHashesSysvar := c.slotHashesEntry.map (·.value)
def stakeHistory (c : SysvarCache) : Option StakeHistory := c.stakeHistoryEntry.map (·.value)
def lastRestartSlot (c : SysvarCache) : Option LastRestartSlot := c.lastRestartSlotEntry.map (·.value)
def recentBlockhashes (c : SysvarCache) : Option RecentBlockhashes := c.recentBlockhashesEntry.map (·.value)

/-- Firedancer `fd_sysvar_cache_restore_one`. -/
def restoreOne (c : SysvarCache) (addr : Pubkey) (lamports : Nat) (data : ByteArray) :
    SysvarCache :=
  if lamports = 0 then c
  else if addr = Pubkey.sysvarClock then
    { c with clockEntry := Restored.of ClockSysvar.decode ClockSysvar.byteSize data }
  else if addr = Pubkey.sysvarEpochSchedule then
    { c with epochScheduleEntry := Restored.of EpochSchedule.decode EpochSchedule.byteSize data }
  else if addr = Pubkey.sysvarEpochRewards then
    { c with epochRewardsEntry := Restored.of EpochRewardsSysvar.decode EpochRewardsSysvar.byteSize data }
  else if addr = Pubkey.sysvarRent then
    { c with rentEntry := Restored.of RentSysvar.decode RentSysvar.byteSize data }
  else if addr = Pubkey.sysvarSlotHashes then
    { c with slotHashesEntry := Restored.of SlotHashesSysvar.decode SlotHashesSysvar.byteSize data }
  else if addr = Pubkey.sysvarStakeHistory then
    { c with stakeHistoryEntry := Restored.of StakeHistory.decode StakeHistory.byteSize data }
  else if addr = Pubkey.sysvarLastRestartSlot then
    { c with lastRestartSlotEntry := Restored.of LastRestartSlot.decode LastRestartSlot.byteSize data }
  else if addr = Pubkey.sysvarRecentBlockhashes then
    { c with recentBlockhashesEntry := Restored.of RecentBlockhashes.decode RecentBlockhashes.byteSize data }
  else c

/-- The sysvar with the 32-byte id `id`, if the runtime has it (the
sysvars `sol_get_sysvar` serves): the bytes it was restored from, which are
its encoding. -/
def byId (sv : SysvarCache) (id : ByteArray) : Option ByteArray :=
  if id = Pubkey.sysvarClock.bytes then sv.clockEntry.map (·.data)
  else if id = Pubkey.sysvarEpochSchedule.bytes then sv.epochScheduleEntry.map (·.data)
  else if id = Pubkey.sysvarEpochRewards.bytes then sv.epochRewardsEntry.map (·.data)
  else if id = Pubkey.sysvarRent.bytes then sv.rentEntry.map (·.data)
  else if id = Pubkey.sysvarSlotHashes.bytes then sv.slotHashesEntry.map (·.data)
  else if id = Pubkey.sysvarStakeHistory.bytes then sv.stakeHistoryEntry.map (·.data)
  else if id = Pubkey.sysvarLastRestartSlot.bytes then sv.lastRestartSlotEntry.map (·.data)
  else none

end SysvarCache
end Svm
