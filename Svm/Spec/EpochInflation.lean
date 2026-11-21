import Svm.Spec.SlotBank

/-! The epoch's inflation budget. SIMD-0525 accounts for each effective
slot duration when converting elapsed slots to time. Integer
inflation uses Firedancer's Q64 floors at each operation; the older path
uses the same binary64 operations and rounding as `fd_rewards.c`. -/
namespace Svm.Epoch

private def fl (n : Nat) := (UInt64.ofNat n).toFloat

private def start (b : SlotBank) : Nat := Id.run do
  let slot (g : Feature) := if b.features.active g then b.features.activationSlot g else u64Max
  let s := min (slot .devnet_and_testnet) (slot .full_inflation_enable)
  let s := if s != u64Max then s else if b.features.active .pico_inflation then slot .pico_inflation else 0
  return EpochSchedule.firstSlotOf b.epochSchedule (EpochSchedule.epochOf b.epochSchedule s - 1)

private def segments (b : SlotBank) (lo hi : Nat) : List (Nat × SlotParams) := Id.run do
  let cuts := SlotParams.reductions.map fun (g,_) => SlotParams.effectiveSlot b.features b.epochSchedule g
  let mut pos := lo
  let mut ps := []
  let atPos := fun i => SlotParams.atSlot b.slotParamsDefault b.features b.epochSchedule i
  for stop in (cuts.filter fun s => lo < s && s < hi).mergeSort ++ [hi] do
    if stop > pos then
      let p := atPos pos
      if stop == hi || (atPos stop).nsPerSlot != p.nsPerSlot then
        ps := (stop-pos,p) :: ps
        pos := stop
  return ps.reverse

private def yearSlots (b : SlotBank) (p : SlotParams) : Float :=
  match p.maxBlockUnits with
  | 52500000 => 90162645.696
  | 45000000 => 105189753.312
  | 37500000 => 126227703.974
  | 30000000 => 157784629.968
  | _ => b.epochInputs.genesisSlotsPerYear.getD ((365.242199*24*60*60*1e9) / fl p.nsPerSlot)

private def fixedDecay (rate taper ns slots : Nat) : Nat := Id.run do
  let q := 2^64
  let den := 200-taper
  let mut term := q*taper/den
  let mut sum := 0
  for i in [:32] do
    sum := sum + term/(2*i+1)
    term := term*taper^2/den^2
  let x := 2*sum*ns/31556925993600000
  let second := x*x/(2*q)
  let mut pow := q-(x-second+second*x/(3*q))
  let mut r := q
  for i in [:64] do
    if slots.testBit i then r := r*pow/q
    pow := pow*pow/q
  return rate*r/q

def budget (b : SlotBank) (cap : Nat) : Option Nat := do
  let lo := start b
  let hi := EpochSchedule.firstSlotOf b.epochSchedule b.epoch
  let slots := EpochSchedule.slotsIn b.epochSchedule b.epoch
  -- SIMD-0607 uses integer decay; SIMD-0550 changes the taper at its own activation.
  if b.features.active .remove_runtime_float_ops then
    let decay : Nat → Nat → Nat → Nat → Nat := fun from_ to_ rate taper =>
      (segments b from_ to_).foldl (fun r (n,p) => fixedDecay r taper p.nsPerSlot n) rate
    let anchor := if b.features.active .double_disinflation_rate then
        min hi (b.features.activationSlot .double_disinflation_rate) else hi
    let floor : Nat := 15000000000000
    let rate := max floor (decay anchor hi (max floor (decay lo anchor 80000000000000 15)) 30)
    return (cap*rate/1000000000000000)*slots*b.slotParams.nsPerSlot/31556925993600000
  let infl ← b.epochInputs.inflation
  guard (infl.size == 5)
  let years := (segments b lo hi).foldl (fun (sum : Float) (n,p) => sum + fl n/yearSlots b p) 0
  let total := max (infl[0]! * Float.pow ((1 : Float)-infl[2]!) years) infl[1]!
  let rate := total - (if years < infl[4]! then infl[3]!*total else 0)
  return ((rate*fl cap)*(fl slots/yearSlots b b.slotParams)).toUInt64.toNat

end Svm.Epoch
