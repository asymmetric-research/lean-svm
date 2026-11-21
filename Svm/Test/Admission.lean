import Svm.Spec.Txn.Execute

namespace Svm.Test.Admission

private def bank : Bank :=
  { features := .ofList [], slot := 1, sysvars := { rent := some ⟨Array.replicate 17 0⟩ }
    epochStakes := .unavailable, blockhashQueue := #[], account := fun _ => none }

private def request (data : ByteArray) (duplicate : Bool) : Txn :=
  let payer : Pubkey := ⟨⟨Array.replicate 32 7⟩, rfl⟩
  let keys := #[payer, Pubkey.computeBudgetProgram]
  { version := .legacy, numSignatures := 1, numReadonlySigned := 0, numReadonlyUnsigned := 1
    staticKeys := if duplicate then keys.push payer else keys
    recentBlockhash := ⟨Array.replicate 32 0⟩, instrs := #[⟨1, #[], data⟩] }

/-- The same duplicate key competes with an error on either side of account checks. -/
def run : IO Unit := do
  let truncated : ByteArray := ⟨#[1]⟩             -- RequestHeapFrame without its u32
  let badSize : ByteArray := ⟨#[1, 0, 4, 0, 0]⟩  -- well-formed request for only 1 KiB
  let .error { stage := .rejected, error := some (.instructionError 0 .invalidInstructionData), .. } :=
      admitTxn bank (request truncated true) | throw (IO.userError "malformed instruction must beat duplicate key")
  let .error { stage := .rejected, error := some .accountLoadedTwice, .. } :=
      admitTxn bank (request badSize true) | throw (IO.userError "duplicate key must beat invalid heap size")
  let .error { stage := .rejected, error := some (.instructionError 0 .invalidInstructionData), .. } :=
      admitTxn bank (request badSize false) | throw (IO.userError "invalid heap size must beat stale blockhash")

end Svm.Test.Admission
