import Svm.Proof
import Svm.Spec.WireBlock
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
#print axioms Svm.Wire.VerifiedTxn.signer_verified
#print axioms Svm.Wire.VerifiedTxn.hash_eq
#print axioms Svm.Wire.VerifiedPackets.at_packet
#print axioms Svm.executeWireBlock_sound
#print axioms Svm.executeWireBlock_packet
#print axioms Svm.SlotBank.commit_isProcessed
#print axioms Svm.SlotBank.commit_isProcessed_of
#print axioms Svm.SlotBank.replay_rejected
#print axioms Svm.nonce_single_use
#print axioms Svm.SlotBank.failed_nonce_txn_spent
#print axioms Svm.SlotBank.nonce_not_reused_after_failure
#print axioms Svm.SlotBank.commit_conserves
#print axioms Svm.SlotBank.no_replay_in_block
#print axioms Svm.no_double_execution
#print axioms Svm.SlotBank.Guarded.rejects
#print axioms Svm.SlotBank.Guarded.copies
#print axioms Svm.SlotBank.commit_unwritten
#print axioms Svm.SlotBank.commit_failed_untouched
#print axioms Svm.TxnCtx.setDataLength_ok
#print axioms Svm.TxnCtx.setOwner_frame
#print axioms Svm.SlotBank.Guarded.of_block
#print axioms Svm.no_double_execution_outcomes
#print axioms Svm.executeInstr_keeps
#print axioms Svm.runInstructions_size
#print axioms Svm.executeAdmitted_after_size
#print axioms Svm.SlotBank.commit_reserved
#print axioms Svm.runInstructions_foreign
#print axioms Svm.foreignKept_inv
#print axioms Svm.Serialize.run_regions
#print axioms Svm.Sys.table_inv
#print axioms Svm.LoaderV3.process_inv
#print axioms Svm.Vote.process_inv
#print axioms Svm.System.execute_inv
#print axioms Svm.SlotBank.commit_foreign
#print axioms Svm.runInstructions_steps
#print axioms Svm.SlotBank.commit_changed
#print axioms Svm.SlotBank.Guarded.footer
#print axioms Svm.SlotBank.nonce_txn_spent
#print axioms Svm.SlotBank.nonce_not_reused_after_success
#print axioms Svm.runInstructions_nonce
#print axioms Svm.nonceKept_inv
#print axioms Svm.SlotBank.nonce_spent
#print axioms Svm.SlotBank.nonce_txn_rejected_after
