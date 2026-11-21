import Svm.Spec.SlotBank

/-! The epoch's inflation budget. SIMD-0525 accounts for each effective
slot duration when converting elapsed slots to time. Integer inflation
uses Firedancer's Q64 floors at each operation; the older path uses the
same binary64 operations and rounding as `fd_rewards.c`. -/
namespace Svm.Epoch

private def nsPerYear : Nat := 31_556_925_993_600_000
private def rateScale : Nat := 1_000_000_000_000_000
private def initialRate : Nat := 80_000_000_000_000
private def floorRate : Nat := 15_000_000_000_000
private def q64 : Nat := 2 ^ 64

private def asFloat (value : Nat) := (UInt64.ofNat value).toFloat

private def inflationStart (bank : SlotBank) : Nat :=
  let activation (gate : Feature) :=
    if bank.features.active gate then bank.features.activationSlot gate else u64Max
  let full := min (activation .devnet_and_testnet) (activation .full_inflation_enable)
  let startSlot := if full != u64Max then full else if bank.features.active .pico_inflation then
      activation .pico_inflation else 0
  bank.epochSchedule.firstSlotOf (bank.epochSchedule.epochOf startSlot - 1)

/-- Consecutive runs of slots with one effective duration, in time order. -/
private def segments (bank : SlotBank) (start stop : Nat) : List (Nat × SlotParams) := Id.run do
  let cuts := SlotParams.reductions.map fun (gate, _) =>
    SlotParams.effectiveSlot bank.features bank.epochSchedule gate
  let atSlot := SlotParams.atSlot bank.slotParamsDefault bank.features bank.epochSchedule
  let mut first := start
  let mut runs := []
  for next in (cuts.filter fun slot => start < slot && slot < stop).mergeSort ++ [stop] do
    if next > first then
      let params := atSlot first
      if next == stop || (atSlot next).nsPerSlot != params.nsPerSlot then
        runs := (next - first, params) :: runs
        first := next
  return runs.reverse

private def yearSlots (bank : SlotBank) (params : SlotParams) : Float :=
  params.slotsPerYear.getD (bank.epochInputs.genesisSlotsPerYear.getD
    (asFloat nsPerYear / asFloat params.nsPerSlot))

/-- Use the odd-power atanh series to obtain -log(1 - taper/100) in Q64.
Approximate exp(-x) for one slot, then raise it to the slot count by repeated squaring. -/
private def fixedDecay (rate taper nsPerSlot slotCount : Nat) : Nat := Id.run do
  let denominator := 200 - taper
  let mut term := q64 * taper / denominator
  let mut sum := 0
  for index in [:32] do
    sum := sum + term / (2 * index + 1)
    term := term * taper ^ 2 / denominator ^ 2
  let exponent := 2 * sum * nsPerSlot / nsPerYear
  let quadratic := exponent * exponent / (2 * q64)
  let mut power := q64 - (exponent - quadratic + quadratic * exponent / (3 * q64))
  let mut factor := q64
  for bit in [:64] do
    if slotCount.testBit bit then factor := factor * power / q64
    power := power * power / q64
  return rate * factor / q64

def budget (bank : SlotBank) (capitalization : Nat) : Option Nat := do
  let start := inflationStart bank
  let stop := bank.epochSchedule.firstSlotOf bank.epoch
  let slotCount := bank.epochSchedule.slotsIn bank.epoch
  -- SIMD-0607 uses integer decay; SIMD-0550 changes the taper at its own activation.
  if bank.features.active .remove_runtime_float_ops then
    let decay (first last rate taper : Nat) :=
      (segments bank first last).foldl (fun acc (count, params) => fixedDecay acc taper params.nsPerSlot count) rate
    let change := if bank.features.active .double_disinflation_rate then
        min stop (bank.features.activationSlot .double_disinflation_rate) else stop
    let atChange := max floorRate (decay start change initialRate 15)
    let rate := max floorRate (decay change stop atChange 30)
    return (capitalization * rate / rateScale) * slotCount * bank.slotParams.nsPerSlot / nsPerYear
  let inflation ← bank.epochInputs.inflation
  guard (inflation.size == 5)
  let years := (segments bank start stop).foldl
    (fun (elapsed : Float) (count, params) => elapsed + asFloat count / yearSlots bank params) 0
  let total := max (inflation[0]! * Float.pow ((1 : Float) - inflation[2]!) years) inflation[1]!
  let rate := total - (if years < inflation[4]! then inflation[3]! * total else 0)
  return ((rate * asFloat capitalization) * (asFloat slotCount / yearSlots bank bank.slotParams)).toUInt64.toNat

end Svm.Epoch
