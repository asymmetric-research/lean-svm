import Svm.Spec.Block

/-! Differential cases emitted by slot_limits_oracle.c. In addition to
the four constraints, check that SlotBank.commit uses the effective limits. -/

open Svm

def schedule (warmup : Nat) : EpochSchedule :=
  { slotsPerEpoch := 128, leaderScheduleSlotOffset := 128, warmup := warmup != 0
    firstNormalEpoch := if warmup = 0 then 0 else 2, firstNormalSlot := if warmup = 0 then 0 else 96 }

def checkCase (v : Array Nat) : Bool := Id.run do
  let disabled := 2 ^ 64 - 1
  let activation : Feature → Nat := fun f =>
    if f = .raise_block_limits_to_100m then (if v[7]! = 1 then 0 else disabled)
    else if f = .reduce_slot_time_to_350ms then v[3]!
    else if f = .reduce_slot_time_to_300ms then v[4]!
    else if f = .reduce_slot_time_to_250ms then v[5]!
    else if f = .reduce_slot_time_to_200ms then v[6]!
    else disabled
  let features : FeatureSet :=
    { active := fun f => activation f ≤ v[1]!, activationSlot := activation }
  let params := SlotParams.atSlot { nsPerSlot := v[2]! } features (schedule v[0]!) v[1]!
  let blockLimit := CostTracker.blockCostLimit features params
  let accountLimit := CostTracker.accountCostLimit features params
  let dataLimit := params.maxBlockAccountsDataSizeDelta
  if #[params.nsPerSlot, blockLimit, accountLimit, dataLimit] != v.extract 8 12 then return false
  let key := Pubkey.systemProgram
  for kind in [:4] do
    for over in [:2] do
      let tracker : CostTracker := match kind with
        | 0 => { blockCost := blockLimit - 1 + over }
        | 2 => { allocatedDataSize := dataLimit - 1 + over }
        | 3 => { blockCost := accountLimit - 1 + over,
                 accountCost := (∅ : AddressMap Nat).insert key (accountLimit - 1 + over) }
        | _ => {}
      let cost : TxnCost :=
        { units := if kind = 1 then accountLimit + over else 1
          allocatedDataSize := if kind = 2 then 1 else 0 }
      let writable := if kind = 3 then [key] else []
      let result := tracker.tryAdd features params writable cost
      if result.isSome != (v[12 + kind * 2 + over]! == 1) then return false
      if let some added := result then
        if added.blockCost != tracker.blockCost + cost.units ||
           added.allocatedDataSize != tracker.allocatedDataSize + cost.allocatedDataSize then return false
        if kind = 3 && added.accountCost != (∅ : AddressMap Nat).insert key accountLimit then return false
  let bank : SlotBank :=
    { features, slot := v[1]!, parentSlot := v[1]! - 1
      epochStakes := .unavailable
      rent := {}, epochSchedule := schedule v[0]!
      slotParamsDefault := { nsPerSlot := v[2]! }
      blockhashQueue := #[], feeRateGovernor := ⟨0, 0, 0, 0, 0⟩
      lamportsPerSignature := 0, capitalization := 0, lthash := ByteArray.empty
      parentBankHash := ByteArray.empty, parentSignatureCount := 0 }
  let tx : Txn :=
    { version := .legacy, numSignatures := 0, numReadonlySigned := 0, numReadonlyUnsigned := 0
      staticKeys := #[], recentBlockhash := ByteArray.empty, instrs := #[] }
  let admitted : Admitted := { rent := bank.rent, keys := #[], writable := #[], before := #[]
                               budget := {unitLimit := 1}, nonce := none }
  let outcome := TxnOutcome.executed ⟨⟨admitted, 0, 0⟩, 0, #[], 0, {}⟩ none
  for over in [:2] do
    let result := ({ bank with cost := { blockCost := blockLimit - 1 + over } }).commit tx outcome
    match result with
    | .ok _ => if v[12 + over]! != 1 then return false
    | .error .costLimit => if v[12 + over]! != 0 then return false
    | .error _ => return false
  return true

def main (args : List String) : IO UInt32 := do
  let some path := args.head? | throw (IO.userError "expected oracle case file")
  let input ← IO.FS.readFile path
  let mut count := 0
  let mut mismatches := 0
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    let values ← (line.splitOn " ").toArray.mapM fun n =>
      match n.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"bad oracle number: {n}")
    if values.size != 20 then throw (IO.userError s!"bad oracle row: {line}")
    count := count + 1
    if !checkCase values then
      mismatches := mismatches + 1
      if mismatches ≤ 5 then IO.eprintln s!"slot limit mismatch: {line}"
  if count = 0 then throw (IO.userError "empty oracle cases")
  IO.println s!"slot limits: {count} cases, {mismatches} mismatches"
  return if mismatches = 0 then 0 else 1
