import Svm.Exec
import Svm.Harness.MainnetBlock
import Lean.Elab.Command
import Lean.Compiler.CSimpAttr
import Lean.Util.CollectAxioms

/-! Check every compiler replacement registered for the SVM, plus the
explicit cached block entry point, without trusting native evaluation.
Runs when the `SvmTest` library is built. -/
open Lean in
run_cmd do
  let env ← getEnv
  let rules := (Compiler.CSimp.ext.getState env).map
  let proofs := rules.fold (init := #[``Svm.Exec.executeTxn_eq, ``Svm.Exec.executeBlocks_eq, ``Svm.Exec.executeBlock_eq, ``Svm.Exec.executeVerifiedBlock_eq,
      ``Svm.Exec.wireBlock_eq_verified, ``Svm.Exec.ProgramCache.lookup_eq,
      ``Svm.Exec.ProgramHistory.select_lookup_eq, ``Svm.Exec.ProgramHistory.select_features_ne,
      ``Svm.Exec.ProgramHistory.count_le, ``Svm.Exec.ProgramHistory.bytes_le,
      ``Svm.Exec.executeBlockCarrying_eq, ``Svm.Exec.executeVerifiedCarrying_eq, ``Svm.Exec.wireBlock_eq_carrying,
      ``Svm.Harness.MainnetBlock.Chain.replayChild_lookup,
      ``Svm.Harness.MainnetBlock.chainStepCarrying_eq, ``Svm.Harness.MainnetBlock.chainTraceCarrying_eq])
    fun names src rule => if `Svm |>.isPrefixOf src then names.push rule.thmName else names
  for name in proofs do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in executable refinement {name}"
  logInfo m!"checked {proofs.size} executable refinement proofs"
