import Svm.Proof
import Svm.Examples.Halve

/-! Prints the axioms the headline theorems depend on.  Expected: the
standard `propext`, `Classical.choice`, `Quot.sound`, plus
`Lean.ofReduceBool` / `Lean.trustCompiler` wherever `bv_decide` is used. -/

#print axioms Svm.runFuel_eq_run
#print axioms Svm.ExitsIn.run
#print axioms Svm.run_exit_inv
#print axioms Svm.refines_of_exits
#print axioms Svm.Examples.halveOpt_refines
#print axioms Svm.prepareInstruction_no_escalation
#print axioms Svm.prepareInstruction_program_in_caller
#print axioms Svm.TxnCtx.canDataBeChanged_ok
#print axioms Svm.TxnCtx.setLamports_ok
#print axioms Svm.TxnCtx.setDataFromSlice_ok
#print axioms Svm.TxnCtx.setOwner_ok
#print axioms Svm.SlotBank.commit_account
#print axioms Svm.executeTxn_alreadyProcessed
#print axioms Svm.SlotBank.commit_isProcessed
#print axioms Svm.SlotBank.commit_isProcessed_of
#print axioms Svm.SlotBank.replay_rejected
#print axioms Svm.nonce_single_use
#print axioms Svm.SlotBank.failed_nonce_txn_spent
#print axioms Svm.SlotBank.nonce_not_reused_after_failure
#print axioms Svm.SlotBank.commit_conserves
