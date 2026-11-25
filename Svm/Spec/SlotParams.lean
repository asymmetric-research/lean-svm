import Svm.Spec.Features
import Svm.Spec.EpochSchedule

/-!
# Slot-dependent cost limits

Models: Firedancer `fd_slot_params_lookup`, `feature_effective_slot`
(`src/flamenco/runtime/fd_slot_params.c`) and `FD_SLOT_PARAMS_*`
(`fd_slot_params.h`). Agave: `runtime/src/slot_params.rs`.

SIMD-0207 raised the block limit from 48M to 50M; SIMD-0256 raised it to
60M. This model starts with the latter baseline, not either historical
activation. SIMD-0306 makes the writable-account limit 40% of that limit.
Genesis may specify a different duration but starts with the 400 ms limits.
Under SIMD-0525 a duration reduction and its budgets take effect at the
start of the epoch after activation, not in the activation slot.
-/

namespace Svm

structure SlotParams where
  nsPerSlot : Nat := 400000000
  maxBlockUnits : Nat := 60000000
  maxWritableAccountUnits : Nat := 24000000
  maxBlockAccountsDataSizeDelta : Nat := 100000000
  /-- Fixed stages specify this rate; genesis supplies its own PoH-derived value. -/
  slotsPerYear : Option Float := none
  deriving Repr, DecidableEq

namespace SlotParams

def reductions : List (Feature × SlotParams) :=
  [(.reduce_slot_time_to_350ms, ⟨350000000, 52500000, 21000000, 87500000, some 90162645.696⟩),
   (.reduce_slot_time_to_300ms, ⟨300000000, 45000000, 18000000, 75000000, some 105189753.312⟩),
   (.reduce_slot_time_to_250ms, ⟨250000000, 37500000, 15000000, 62500000, some 126227703.974⟩),
   (.reduce_slot_time_to_200ms, ⟨200000000, 30000000, 12000000, 50000000, some 157784629.968⟩)]

/-- `ULONG_MAX` denotes a disabled feature or an unreachable effective slot. -/
def effectiveSlot (features : FeatureSet) (schedule : EpochSchedule) (gate : Feature) : Nat :=
  let max := 2 ^ 64 - 1
  let activation := features.activationSlot gate
  if !features.active gate || activation = max then max
  else EpochSchedule.firstSlotOf schedule (min (EpochSchedule.epochOf schedule activation + 1) max)

/-- A reduction never increases the duration, even if gates activate out
of order. Several effective gates select the shortest eligible duration. -/
def atSlot (initial : SlotParams) (features : FeatureSet) (schedule : EpochSchedule) (slot : Nat) :
    SlotParams :=
  reductions.foldl (init := initial) fun current (gate, params) =>
    let effective := effectiveSlot features schedule gate
    if params.nsPerSlot ≤ current.nsPerSlot && effective ≠ 2 ^ 64 - 1 && effective ≤ slot
    then params else current

end SlotParams
end Svm
