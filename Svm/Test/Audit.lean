import Svm.Proof
import Svm.Spec.WireBlock
import Svm.Examples.Halve
import Lean.Util.CollectAxioms

/-! The axioms behind the headline theorems, checked when the `SvmTest`
library is built. A theorem may use only `propext`, `Classical.choice` and
`Quot.sound`. A theorem in `native` may also trust the compiled `bv_decide`
certificates it was proved with (`<decl>._native.*` axioms). -/
open Lean in
run_cmd do
  let core := #[``propext, ``Classical.choice, ``Quot.sound]
  let native := #[``Svm.Examples.halveOpt_refines]
  let theorems := #[
    ``Svm.AccountStore.ext, ``Svm.AccountStore.mem_entries, ``Svm.AccountStore.total_put,
    ``Svm.AccountDelta.lookup_applyTo, ``Svm.SlotBank.accounts_put, ``Svm.SlotBank.capitalizationAccounted_putTracked,
    ``Svm.Crypto.Multiscalar.sum253_eq_linearCombination,
    ``Svm.runFuel_eq_run, ``Svm.ExitsIn.run, ``Svm.run_exit_inv, ``Svm.refines_of_exits,
    ``Svm.Examples.halveOpt_refines, ``Svm.prepareInstruction_no_escalation,
    ``Svm.prepareInstruction_program_in_caller, ``Svm.TxnCtx.canDataBeChanged_ok,
    ``Svm.TxnCtx.setLamports_ok, ``Svm.TxnCtx.setDataFromSlice_ok, ``Svm.TxnCtx.setOwner_ok,
    ``Svm.SlotBank.commit_account, ``Svm.executeTxn_alreadyProcessed,
    ``Svm.Wire.VerifiedTxn.signer_verified, ``Svm.Wire.VerifiedTxn.hash_eq,
    ``Svm.Wire.parse_eq, ``Svm.Wire.message_eq, ``Svm.Wire.parse_canonical, ``Svm.Wire.verify_ne_noncanonical,
    ``Svm.Wire.VerifiedPackets.at_packet, ``Svm.executeWireBlock_sound,
    ``Svm.executeWireBlock_packet, ``Svm.SlotBank.commit_isProcessed,
    ``Svm.SlotBank.commit_isProcessed_of, ``Svm.SlotBank.replay_rejected, ``Svm.nonce_single_use,
    ``Svm.SlotBank.failed_nonce_txn_spent, ``Svm.SlotBank.nonce_not_reused_after_failure,
    ``Svm.SlotBank.commit_conserves, ``Svm.SlotBank.no_replay_in_block, ``Svm.no_double_execution,
    ``Svm.SlotBank.Guarded.rejects, ``Svm.SlotBank.Guarded.copies, ``Svm.SlotBank.commit_unwritten,
    ``Svm.SlotBank.commit_failed_untouched, ``Svm.TxnCtx.setDataLength_ok,
    ``Svm.TxnCtx.setOwner_frame, ``Svm.SlotBank.Guarded.of_block,
    ``Svm.no_double_execution_outcomes, ``Svm.executeInstr_keeps, ``Svm.runInstructions_size,
    ``Svm.executeAdmitted_after_size, ``Svm.SlotBank.commit_reserved,
    ``Svm.runInstructions_foreign, ``Svm.foreignKept_inv, ``Svm.Serialize.run_regions,
    ``Svm.serialize_regionsValid, ``Svm.pushAccounts_regionsValid, ``Svm.Memory.translate_account_write,
    ``Svm.Memory.grow_account_authorized, ``Svm.runFuel_regionsValid, ``Svm.BpfRun.Returned.regionsValid,
    ``Svm.pullAccounts_keep,
    ``Svm.Sys.table_inv, ``Svm.LoaderV3.process_inv, ``Svm.Vote.process_inv,
    ``Svm.System.execute_inv, ``Svm.SlotBank.commit_foreign, ``Svm.runInstructions_steps,
    ``Svm.SlotBank.commit_changed, ``Svm.SlotBank.Guarded.footer, ``Svm.SlotBank.nonce_txn_spent,
    ``Svm.SlotBank.nonce_not_reused_after_success, ``Svm.runInstructions_nonce,
    ``Svm.nonceKept_inv, ``Svm.SlotBank.nonce_spent, ``Svm.SlotBank.nonce_txn_rejected_after,
    ``Svm.EpochRewardsSysvar.decode_writeDistributed, ``Svm.EpochRewardsSysvar.decode_deactivate,
    ``Svm.StakeDelegation.decode_writeReward, ``Svm.StakeDelegation.writeReward_frame,
    ``Svm.Vote.v4PendingRewards, ``Svm.Vote.pendingDelegatorRewards,
    ``Svm.Precompile.records16_read, ``Svm.Precompile.records8_read, ``Svm.Elf.Ehdr.flags_read]
  for name in theorems do
    for ax in ← collectAxioms name do
      unless core.contains ax || (native.contains name && ax.components.contains `_native) do
        throwError "{name} depends on an unexpected axiom {ax}"
  logInfo m!"checked the axioms of {theorems.size} theorems"
