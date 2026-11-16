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
