import Svm.Spec.WireBlock

open Svm

/-- No clock/rent sysvars: a block that gets through wire admission must
reach the distinct execution error `.prepare`. -/
private def bank : SlotBank :=
  { features := .ofList [], slot := 1, parentSlot := 0, account := fun _ => none,
    parentAccount := fun _ => none, epochStakes := .unavailable, rent := .empty, epochSchedule := .empty,
    blockhashQueue := #[], feeRateGovernor := ⟨0, 0, 0, 0, 0⟩, lamportsPerSignature := 0,
    capitalization := 0, lthash := .empty, parentBankHash := .empty, parentSignatureCount := 0 }

private def check (packets : List ByteArray) (want : WireBlockError) : IO Unit := do
  match executeWireBlock bank ⟨packets, .empty, none⟩ with
  | .ok _ => throw (IO.userError "unexpected successor bank")
  | .error e => unless e == want do throw (IO.userError s!"expected {repr want}, got {repr e}")

def main (args : List String) : IO Unit := do
  let [first, second, bad] ← args.mapM (fun (s : String) => IO.FS.readBinFile s)
    | throw (IO.userError "expected two signed packets and one bad signature")
  check [first, second] (.execution .prepare)
  check [first, bad, .empty] (.admission ⟨1, .invalidSignature⟩)
  check [first, second, .empty] (.admission ⟨2, .malformedPacket⟩)
  IO.println "Wire block: typed first-error indices and post-admission execution error checked"
