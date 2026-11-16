import Svm.Spec.Runtime.InstrError

/-!
# Transaction errors

Firedancer `FD_RUNTIME_TXN_ERR_*` (`src/flamenco/runtime/fd_runtime_err.h`);
Agave `solana_transaction_error::TransactionError`.
-/

namespace Svm

inductive TxnError where
  | accountLoadedTwice | accountNotFound | programAccountNotFound | insufficientFundsForFee
  | invalidAccountForFee | alreadyProcessed | blockhashNotFound
  /-- Instruction number `index` failed. -/
  | instructionError (index : Nat) (e : InstrError)
  | invalidProgramForExecution | unsupportedVersion | tooManyAccountLocks
  | addressLookupTableNotFound | invalidAddressLookupTableOwner | invalidAddressLookupTableData
  | invalidAddressLookupTableIndex | duplicateInstruction | insufficientFundsForRent
  | maxLoadedAccountsDataSizeExceeded | invalidLoadedAccountsDataSizeLimit | unbalancedTransaction
  deriving Repr

/-- Firedancer's (negated) error number; Agave's discriminant plus one. -/
def TxnError.code : TxnError → Nat
  | .accountLoadedTwice => 2
  | .accountNotFound => 3
  | .programAccountNotFound => 4
  | .insufficientFundsForFee => 5
  | .invalidAccountForFee => 6
  | .alreadyProcessed => 7
  | .blockhashNotFound => 8
  | .instructionError .. => 9
  | .invalidProgramForExecution => 14
  | .unsupportedVersion => 19
  | .tooManyAccountLocks => 23
  | .addressLookupTableNotFound => 24
  | .invalidAddressLookupTableOwner => 25
  | .invalidAddressLookupTableData => 26
  | .invalidAddressLookupTableIndex => 27
  | .duplicateInstruction => 31
  | .insufficientFundsForRent => 32
  | .maxLoadedAccountsDataSizeExceeded => 33
  | .invalidLoadedAccountsDataSizeLimit => 34
  | .unbalancedTransaction => 37

end Svm
