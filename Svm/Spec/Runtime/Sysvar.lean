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
the sysvar counts as absent.
-/

namespace Svm

/-- Decoded sysvars; `none` means absent or invalid. -/
structure SysvarCache where
  clock : Option ClockSysvar := none
  epochSchedule : Option EpochSchedule := none
  epochRewards : Option EpochRewardsSysvar := none
  rent : Option RentSysvar := none
  slotHashes : Option SlotHashesSysvar := none
  stakeHistory : Option StakeHistory := none
  lastRestartSlot : Option LastRestartSlot := none
  recentBlockhashes : Option RecentBlockhashes := none

namespace SysvarCache

/-- Firedancer `fd_sysvar_cache_restore_one`. -/
def restoreOne (c : SysvarCache) (addr : Pubkey) (lamports : Nat) (data : ByteArray) :
    SysvarCache :=
  if lamports = 0 then c
  else if addr = Pubkey.sysvarClock then
    { c with clock := ClockSysvar.decode (data.extract 0 ClockSysvar.byteSize) }
  else if addr = Pubkey.sysvarEpochSchedule then
    { c with epochSchedule := EpochSchedule.decode (data.extract 0 EpochSchedule.byteSize) }
  else if addr = Pubkey.sysvarEpochRewards then
    { c with epochRewards := EpochRewardsSysvar.decode (data.extract 0 EpochRewardsSysvar.byteSize) }
  else if addr = Pubkey.sysvarRent then
    { c with rent := RentSysvar.decode (data.extract 0 RentSysvar.byteSize) }
  else if addr = Pubkey.sysvarSlotHashes then
    { c with slotHashes := SlotHashesSysvar.decode (data.extract 0 SlotHashesSysvar.byteSize) }
  else if addr = Pubkey.sysvarStakeHistory then
    { c with stakeHistory := StakeHistory.decode (data.extract 0 StakeHistory.byteSize) }
  else if addr = Pubkey.sysvarLastRestartSlot then
    { c with lastRestartSlot := LastRestartSlot.decode (data.extract 0 LastRestartSlot.byteSize) }
  else if addr = Pubkey.sysvarRecentBlockhashes then
    { c with recentBlockhashes := RecentBlockhashes.decode (data.extract 0 RecentBlockhashes.byteSize) }
  else c

/-- The sysvar with the 32-byte id `id`, if the runtime has it (the
sysvars `sol_get_sysvar` serves). -/
def byId (sv : SysvarCache) (id : ByteArray) : Option ByteArray :=
  if id = Pubkey.sysvarClock.bytes then sv.clock.map ClockSysvar.encode
  else if id = Pubkey.sysvarEpochSchedule.bytes then sv.epochSchedule.map EpochSchedule.encode
  else if id = Pubkey.sysvarEpochRewards.bytes then sv.epochRewards.map EpochRewardsSysvar.encode
  else if id = Pubkey.sysvarRent.bytes then sv.rent.map RentSysvar.encode
  else if id = Pubkey.sysvarSlotHashes.bytes then sv.slotHashes.map SlotHashesSysvar.encode
  else if id = Pubkey.sysvarStakeHistory.bytes then sv.stakeHistory.map StakeHistory.encode
  else if id = Pubkey.sysvarLastRestartSlot.bytes then sv.lastRestartSlot.map LastRestartSlot.encode
  else none

end SysvarCache
end Svm
