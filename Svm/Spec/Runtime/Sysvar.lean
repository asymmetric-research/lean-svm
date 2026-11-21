import Svm.Spec.Runtime.Ids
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

/-- Raw (bincode) contents of the cached sysvars; `none` = absent or
invalid. -/
structure SysvarCache where
  clock : Option ByteArray := none
  epochSchedule : Option ByteArray := none
  epochRewards : Option ByteArray := none
  rent : Option ByteArray := none
  slotHashes : Option ByteArray := none
  stakeHistory : Option ByteArray := none
  lastRestartSlot : Option ByteArray := none
  recentBlockhashes : Option ByteArray := none

namespace SysvarCache

def u64At (b : ByteArray) (off : Nat) : Nat := loadLE b off 8

def validClock (d : ByteArray) : Bool := d.size ≥ 40
def validRent (d : ByteArray) : Bool := d.size ≥ 17
def validLastRestartSlot (d : ByteArray) : Bool := d.size ≥ 8
def validEpochSchedule := EpochSchedule.valid
def validEpochRewards := EpochRewardsSysvar.valid

def validRecentBlockhashes (d : ByteArray) : Bool :=
  d.size ≥ 8 && (let len := u64At d 0; len * 40 < 2 ^ 64 && d.size - 8 ≥ len * 40)

def validSlotHashes (d : ByteArray) : Bool :=
  d.size ≥ 8 && (let cnt := u64At d 0; cnt ≤ 512 && d.size ≥ 8 + cnt * 40)

def validStakeHistory (d : ByteArray) : Bool :=
  d.size ≥ 8 && (let len := u64At d 0; len * 32 + 8 < 2 ^ 64 && d.size ≥ len * 32 + 8)

def check (valid : ByteArray → Bool) (max : Nat) (data : ByteArray) : Option ByteArray :=
  let d := data.extract 0 max
  if valid d then some d else none

/-- Firedancer `fd_sysvar_cache_restore_one`. -/
def restoreOne (c : SysvarCache) (addr : Pubkey) (lamports : Nat) (data : ByteArray) :
    SysvarCache :=
  if lamports = 0 then c
  else if addr = Pubkey.sysvarClock then { c with clock := check validClock 40 data }
  else if addr = Pubkey.sysvarEpochRewards then
    { c with epochRewards := check validEpochRewards EpochRewardsSysvar.byteSize data }
  else if addr = Pubkey.sysvarEpochSchedule then
    { c with epochSchedule := check validEpochSchedule EpochSchedule.byteSize data }
  else if addr = Pubkey.sysvarLastRestartSlot then
    { c with lastRestartSlot := check validLastRestartSlot 8 data }
  else if addr = Pubkey.sysvarRecentBlockhashes then
    { c with recentBlockhashes := check validRecentBlockhashes 6008 data }
  else if addr = Pubkey.sysvarRent then { c with rent := check validRent 17 data }
  else if addr = Pubkey.sysvarSlotHashes then
    { c with slotHashes := check validSlotHashes 20488 data }
  else if addr = Pubkey.sysvarStakeHistory then
    { c with stakeHistory := check validStakeHistory 16392 data }
  else c

end SysvarCache
end Svm
