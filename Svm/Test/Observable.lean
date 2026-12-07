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
  let admitted : Admitted := { rent := {}, keys, writable := #[true, false], before := #[a, emptyAccount]
                               budget := { unitLimit := 100, loadedAccountsDataSizeLimit := 32769 }, nonce := none }
  let paid : PaidTxn := { admitted := { admitted with nonce := some ⟨0, advanced⟩ }
                          feePayerLamports := 49, signatureFee := 1 }
  let err := TxnError.instructionError 0 (.custom 42)
  let features := FeatureSet.ofList [.virtual_address_space_adjustments]
  let view := observeTxn features tx
  let admission := view (.rejected err)
  let invoked := view (.executed ⟨paid, 1, admitted.before, 0, {data := bytes}⟩ (some err))
  unless admission.instruction.custom == 42 && admission.fees == (0, 0) && admission.execution.isNone &&
      admission.modified.isEmpty && admission.rollback.isEmpty do throw (IO.userError "wrong rejection effects")
  unless invoked.instruction == ⟨(InstrError.custom 42).code, 0⟩ && invoked.fees == (1, 0) && invoked.execution == some (100, (solfuzzHash bytes).toNat) &&
      invoked.modified.map (·.2.dataHash) == #[0] &&
      invoked.rollback.map (fun (_, v) => (v.lamports, v.dataHash)) == #[(49, (solfuzzHash advanced).toNat)] do
    throw (IO.userError "wrong failed precompile or nonce-payer effects")
  let loadFailure := TxnOutcome.feesOnly paid 1 .programAccountNotFound
  let feesOnly := view loadFailure
  let emptyHash := (solfuzzHash ByteArray.empty).toNat
  unless feesOnly.execution == some (0, emptyHash) && feesOnly.loadedDataSize == 1 && feesOnly.modified.isEmpty &&
      feesOnly.rollback == invoked.rollback && feesOnly.fees == invoked.fees do
    throw (IO.userError "wrong fees-only effects")
  let noop := TxnOutcome.noop admitted .invalidAccountForFee
  let unpaid := view noop
  unless unpaid.execution == some (100, emptyHash) && unpaid.loadedDataSize == 32769 &&
      unpaid.fees == (0, 0) && unpaid.modified.isEmpty && unpaid.rollback.isEmpty do
    throw (IO.userError "wrong no-op effects")
  -- The no-op uses its full CU limit and one more account-data page.
  unless (txnCost features tx noop).units == (txnCost features tx loadFailure).units + 100 + accountDataPageCost do
    throw (IO.userError "wrong no-op or fees-only cost")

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
