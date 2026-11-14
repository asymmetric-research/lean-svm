import Svm.Spec.Basic

/-!
# Instruction errors

Firedancer `FD_EXECUTOR_INSTR_ERR_*` (`src/flamenco/runtime/fd_executor_err.h`);
Agave `solana_instruction::error::InstructionError`.  The constructors are in
Agave's order, and Firedancer's number for an error is its position plus
one.
-/

namespace Svm

/-- Firedancer `FD_EXECUTOR_INSTR_ERR_*`; Agave `InstructionError`. -/
inductive InstrError where
  | genericError | invalidArgument | invalidInstructionData | invalidAccountData
  | accountDataTooSmall | insufficientFunds | incorrectProgramId | missingRequiredSignature
  | accountAlreadyInitialized | uninitializedAccount | unbalancedInstruction | modifiedProgramId
  | externalAccountLamportSpend | externalAccountDataModified | readonlyLamportChange
  | readonlyDataModified | duplicateAccountIndex | executableModified | rentEpochModified
  | notEnoughAccountKeys | accountDataSizeChanged | accountNotExecutable | accountBorrowFailed
  | accountBorrowOutstanding | duplicateAccountOutOfSync
  | custom (code : U32)
  | invalidError | executableDataModified | executableLamportChange
  | executableAccountNotRentExempt | unsupportedProgramId | callDepth | missingAccount
  | reentrancyNotAllowed | maxSeedLengthExceeded | invalidSeeds | invalidRealloc
  | computationalBudgetExceeded | privilegeEscalation | programEnvironmentSetupFailure
  | programFailedToComplete | programFailedToCompile | immutable | incorrectAuthority
  | borshIoError | accountNotRentExempt | invalidAccountOwner | arithmeticOverflow
  | unsupportedSysvar | illegalOwner | maxAccountsDataAllocationsExceeded | maxAccountsExceeded
  | maxInstructionTraceLengthExceeded | builtinProgramsMustConsumeComputeUnits
  deriving DecidableEq, Repr

/-- Firedancer's (negated) error number: Agave's discriminant plus one. -/
def InstrError.code : InstrError → Nat
  | .genericError => 1
  | .invalidArgument => 2
  | .invalidInstructionData => 3
  | .invalidAccountData => 4
  | .accountDataTooSmall => 5
  | .insufficientFunds => 6
  | .incorrectProgramId => 7
  | .missingRequiredSignature => 8
  | .accountAlreadyInitialized => 9
  | .uninitializedAccount => 10
  | .unbalancedInstruction => 11
  | .modifiedProgramId => 12
  | .externalAccountLamportSpend => 13
  | .externalAccountDataModified => 14
  | .readonlyLamportChange => 15
  | .readonlyDataModified => 16
  | .duplicateAccountIndex => 17
  | .executableModified => 18
  | .rentEpochModified => 19
  | .notEnoughAccountKeys => 20
  | .accountDataSizeChanged => 21
  | .accountNotExecutable => 22
  | .accountBorrowFailed => 23
  | .accountBorrowOutstanding => 24
  | .duplicateAccountOutOfSync => 25
  | .custom _ => 26
  | .invalidError => 27
  | .executableDataModified => 28
  | .executableLamportChange => 29
  | .executableAccountNotRentExempt => 30
  | .unsupportedProgramId => 31
  | .callDepth => 32
  | .missingAccount => 33
  | .reentrancyNotAllowed => 34
  | .maxSeedLengthExceeded => 35
  | .invalidSeeds => 36
  | .invalidRealloc => 37
  | .computationalBudgetExceeded => 38
  | .privilegeEscalation => 39
  | .programEnvironmentSetupFailure => 40
  | .programFailedToComplete => 41
  | .programFailedToCompile => 42
  | .immutable => 43
  | .incorrectAuthority => 44
  | .borshIoError => 45
  | .accountNotRentExempt => 46
  | .invalidAccountOwner => 47
  | .arithmeticOverflow => 48
  | .unsupportedSysvar => 49
  | .illegalOwner => 50
  | .maxAccountsDataAllocationsExceeded => 51
  | .maxAccountsExceeded => 52
  | .maxInstructionTraceLengthExceeded => 53
  | .builtinProgramsMustConsumeComputeUnits => 54

end Svm
