import Svm.Conformance.Observable

namespace Svm.Test.Observable
open Conformance

/-- The same precompile error is visible during admission but its custom
code is suppressed when invoked. A nonce payer appears just once in rollback;
CU exhaustion masks the modified data hash, not the rollback data hash. -/
private def checkTxn : IO Unit := do
  let program := Pubkey.ed25519Precompile
  let bytes : ByteArray := ⟨#[1, 2]⟩
  let advanced : ByteArray := ⟨#[7, 8]⟩
  let a := { emptyAccount with lamports := 50, data := bytes }
  let keys := #[Pubkey.zero, program]
  let tx : Txn := { version := .legacy, numSignatures := 1, numReadonlySigned := 0, numReadonlyUnsigned := 1
                    staticKeys := keys, recentBlockhash := .empty, instrs := #[⟨1, #[], .empty⟩] }
  let failed : TxnOutcome :=
    { stage := .executed, keys, error := some (.instructionError 0 (.custom 42)), writable := #[true, false]
      before := #[a, emptyAccount], after := #[a, emptyAccount], feePayerLamports := 49, signatureFee := 1
      nonce := some ⟨0, advanced⟩ }
  let view := observeTxn (.ofList [.virtual_address_space_adjustments]) tx
  let admission := view { failed with stage := .rejected }
  let invoked := view failed
  unless admission.instruction.custom == 42 && admission.fees == (0, 0) && admission.execution.isNone &&
      admission.modified.isEmpty && admission.rollback.isEmpty do throw (IO.userError "wrong rejection effects")
  unless invoked.instruction == ⟨(InstrError.custom 42).code, 0⟩ && invoked.fees == (1, 0) && invoked.execution.isSome &&
      invoked.modified.map (·.2.dataHash) == #[0] &&
      invoked.rollback.map (fun (_, v) => (v.lamports, v.dataHash)) == #[(49, (solfuzzHash advanced).toNat)] do
    throw (IO.userError "wrong failed precompile or nonce-payer effects")
  let feesOnly := view {failed with stage := .feesOnly}
  unless feesOnly.execution.isSome && feesOnly.modified.isEmpty && feesOnly.rollback == invoked.rollback &&
      feesOnly.fees == invoked.fees do throw (IO.userError "fee-only transaction compared as rejected or executed")

/-- Actual syscall failure and a subsequent failed pop can report the same
instruction error but differ in whether the fixture exposes input regions. -/
private def checkSyscall : IO Unit := do
  let input : InputRegion := ⟨16, ⟨#[9]⟩, 1, true, 0⟩
  let s : SysState :=
    { vm := { reg := Vector.replicate 16 7, pc := 0, frames := [], cu := 8, mem := ⟨.empty, .empty, .empty, #[input], 0⟩ }
      ctx := { features := .ofList [], txn := { keys := #[], accounts := #[] }, instr := ⟨0, #[], .empty⟩
               isDeprecated := false, epochStakes := .unavailable }
      memCfg := ⟨false, false, true⟩ }
  let .ok pop := observeSyscall (.ok ()) s | throw (IO.userError "unexpected pop gap")
  let .ok call := observeSyscall (.error (.failed (.instr .callDepth))) s | throw (IO.userError "unexpected syscall gap")
  unless pop.fault == syscallFault? InstrError.callDepth.code 3 && call.fault == pop.fault &&
      pop.r0 == 0 && pop.regions.size == 1 && call.regions.isEmpty do throw (IO.userError "wrong post-pop effects")
  let .error .epochStake := observeSyscall (.error (.gap .epochStake)) s | throw (IO.userError "gap reported as a fault")

def run : IO Unit := do
  checkTxn
  checkSyscall
  let .ok .rejected := observeBlock {} (.error (.failed .costLimit)) | throw (IO.userError "cost failure not rejected")
  let .error (.gap .newEpoch) := observeBlock {} (.error (.gap .newEpoch)) | throw (IO.userError "gap compared as rejection")
  let .error (.failed .finalize) := observeBlock {} (.error (.failed .finalize))
    | throw (IO.userError "unusable finalization input compared as rejection")

end Svm.Test.Observable
