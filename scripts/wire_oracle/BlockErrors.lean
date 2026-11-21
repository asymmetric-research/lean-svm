import Svm.Spec.WireBlock

open Svm

/-- No clock/rent sysvars: a block that gets through wire admission must
reach the distinct execution error `.prepare`. -/
private def bank : SlotBank :=
  { features := .ofList [], slot := 1, parentSlot := 0, account := fun _ => none,
    parentAccount := fun _ => none, epochStakes := .unavailable, rent := .empty, epochSchedule := .empty,
    blockhashQueue := #[], feeRateGovernor := ⟨0, 0, 0, 0, 0⟩, lamportsPerSignature := 0,
    capitalization := 0, lthash := .empty, parentBankHash := .empty, parentSignatureCount := 0 }

private def check (packets : List ByteArray) (want : WireBlockError) (b : SlotBank := bank) : IO Unit := do
  match executeWireBlock b ⟨packets, .empty, none⟩ with
  | .ok _ => throw (IO.userError "unexpected successor bank")
  | .error e => unless e == want do throw (IO.userError s!"expected {repr want}, got {repr e}")

def main (args : List String) : IO Unit := do
  let [first, second, bad] ← args.mapM (fun (s : String) => IO.FS.readBinFile s)
    | throw (IO.userError "expected two signed packets and one bad signature")
  check [first, second] (.execution .prepare)
  check [first, bad, .empty] (.admission ⟨1, .invalidSignature⟩)
  check [first, second, .empty] (.admission ⟨2, .malformedPacket⟩)
  let genesis := {bank with slot := 0}
  check [first, second] (.gap .genesis) genesis
  check [first, bad] (.admission ⟨1, .invalidSignature⟩) genesis
  let scheduled := {bank with epochSchedule := SlotBank.le 8 32 ++ SlotBank.zeros 25}
  check [first] (.gap .newEpoch) {scheduled with slot := 32, parentSlot := 31}
  check [first] (.gap .epochActivation) {scheduled with slot := 31, parentSlot := 30}
  let active := (SlotBank.le 8 1 ++ SlotBank.le 8 1 ++ SlotBank.zeros 64).push 1
  check [first] (.gap .partitionedRewards) (bank.setSysvar Pubkey.sysvarEpochRewards active)
  IO.println "Wire block: indexed admission failures, execution errors and all four coverage gaps checked"
