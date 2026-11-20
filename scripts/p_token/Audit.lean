import Svm.Exec
import Lean.Util.CollectAxioms
import Svm.Proof
import Svm.Examples.PToken.Accounting
import Svm.Examples.PToken.TransferBlock
import Svm.Examples.PToken.ZeroTransfer
import Svm.Examples.PToken.OwnerBank
import Svm.Examples.PToken.SelfBank
import Svm.Examples.PToken.History
import Svm.Examples.PToken.BankLedger
import Svm.Examples.PToken.Runtime
#print axioms Svm.Examples.PToken.transfer_conserves
#print axioms Svm.Examples.PToken.burn_conserves
#print axioms Svm.Examples.PToken.mint_conserves
#print axioms Svm.Examples.PToken.native_transfer_backing
#print axioms Svm.Examples.PToken.close_conserves
#print axioms Svm.Examples.PToken.transferWords_decode
#print axioms Svm.Examples.PToken.hasTransferBlock_of_words
#print axioms Svm.Examples.PToken.transfer_block
#print axioms Svm.Examples.PToken.transfer_block_of_translations
#print axioms Svm.Examples.PToken.FlatTransfer.readback
#print axioms Svm.Examples.PToken.FlatTransfer.readback_serialized
#print axioms Svm.Examples.PToken.hasTransferReturn_of_words
#print axioms Svm.Examples.PToken.FlatTransfer.resolved_exit
#print axioms Svm.Examples.PToken.FlatTransfer.post_fields
#print axioms Svm.Examples.PToken.FlatTransfer.resolved_writeback
#print axioms Svm.BytesAt.of_frame
#print axioms Svm.ResolvedAccount.same_slot
#print axioms Svm.AlignedInput.serialize_three
#print axioms Svm.AlignedOutput.duplicate
#print axioms Svm.AlignedOutput.fresh
#print axioms Svm.AlignedOutput.pull_flat
#print axioms Svm.AlignedOutput.roundtrip_three
#print axioms Svm.AlignedOutput.write_three
#print axioms Svm.AlignedOutput.deserialize_slots
#print axioms Svm.BpfRun.committed_slots
#print axioms Svm.run_exit_exitsInS_executor
#print axioms Svm.Program.run_exit_accounts
#print axioms Svm.TxnCtx.instrAcct?_after_setDataFromSlice
#print axioms Svm.Machine.Steps.then_exit
#print axioms Svm.Memory.load_store_input
#print axioms Svm.Memory.inputIdx_eq_of_bounds
#print axioms Svm.Memory.translate_input
#print axioms Svm.Memory.load_store_disjoint
#print axioms Svm.Memory.growForWrite_eq_of_translate
#print axioms Svm.FlatInput.translate
#print axioms Svm.FlatInput.bufferAfter
#print axioms Svm.TxnCtx.setDataFromSlice_accounts
#print axioms Svm.step_eq_stepFast
#print axioms Svm.Examples.PToken.pop_conserves_lamports
#print axioms Svm.Examples.PToken.failed_commit_preserves_account
#print axioms Svm.Machine.Steps.run
#print axioms Svm.Examples.PToken.OwnerTransfer.reads
#print axioms Svm.Examples.PToken.OwnerTransfer.rejection_guards
#print axioms Svm.Examples.PToken.OwnerTransfer.entrypoint
#print axioms Svm.Examples.PToken.OwnerTransfer.execute
#print axioms Svm.Examples.PToken.OwnerTransfer.execute_zero
#print axioms Svm.CodeBlock.Matches.fetch
#print axioms Svm.RunsTo.bind
#print axioms Svm.exec_lddw_at
#print axioms Svm.AlignedInput.serialize_call
#print axioms Svm.AlignedInput.word_align8
#print axioms Svm.FlatInput.reads_slice
#print axioms Svm.AlignedOutput.writeback_original
#print axioms Svm.bpfExecute_of_exits

#print axioms Svm.AccountTable.total_after_two
#print axioms Svm.ByteFrame.extract
#print axioms Svm.Examples.PToken.OwnerTransfer.Effect.totals
#print axioms Svm.Examples.PToken.OwnerTransfer.execute_conserves

#print axioms Svm.executeTxn_charged_accounts
#print axioms Svm.SlotBank.failed_txn_preserves_program
#print axioms Svm.Examples.PToken.Ledger.failed_txn_accounts
#print axioms Svm.Examples.PToken.Ledger.failed_txn_supply

#print axioms Svm.executeTopLevel_bpf_ok
#print axioms Svm.Examples.PToken.OwnerTransfer.topLevel
#print axioms Svm.Examples.PToken.OwnerTransfer.topLevel_zero

#print axioms Svm.SlotBank.commit_success_at
#print axioms Svm.Admitted.Successful.commit_unchanged_key
#print axioms Svm.Examples.PToken.Ledger.SupplyAccounted.pair_bound
#print axioms Svm.Examples.PToken.SingleOwnerCall.outcome
#print axioms Svm.Examples.PToken.SingleOwnerCall.preserves_supply

#print axioms Svm.Memory.StackWord.store_away
#print axioms Svm.exec_load_of_read
#print axioms Svm.exec_store_translated
#print axioms Svm.Examples.PToken.SelfTransfer.reaches_alias
#print axioms Svm.Examples.PToken.SelfTransfer.execute
#print axioms Svm.Examples.PToken.SelfTransfer.topLevel
#print axioms Svm.Examples.PToken.SingleSelfCall.outcome

#print axioms Svm.SlotBank.Live.commit
#print axioms Svm.EveryInstruction.preserves
#print axioms Svm.Admitted.Successful.commitView
#print axioms Svm.Examples.PToken.CoveredTransfer.execute
#print axioms Svm.Examples.PToken.TransferBatchCall.authorized
#print axioms Svm.Examples.PToken.TransferBatchCall.outcome
#print axioms Svm.Examples.PToken.checkTransferBatch_sound
#print axioms Svm.Examples.PToken.Ledger.CoveredTxn.of_checked
#print axioms Svm.Examples.PToken.TransferBatch.frame
#print axioms Svm.Examples.PToken.TransferBatch.untouched
#print axioms Svm.Examples.PToken.TransferBatch.balance
#print axioms Svm.EveryTxn.preserves
#print axioms Svm.Examples.PToken.Ledger.BalancesAccounted.balance_sum
#print axioms Svm.Examples.PToken.Ledger.executeBlockTxns_preserves

-- Enforce the trust boundary for the full execution claims and rejection prefixes.
open Lean in
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in #[``Svm.Examples.PToken.OwnerTransfer.execute,
                 ``Svm.Examples.PToken.OwnerTransfer.execute_zero,
                 ``Svm.Examples.PToken.OwnerTransfer.execute_conserves,
                 ``Svm.Examples.PToken.OwnerTransfer.topLevel,
                 ``Svm.Examples.PToken.OwnerTransfer.topLevel_zero,
                 ``Svm.Examples.PToken.Ledger.failed_txn_supply,
                 ``Svm.Examples.PToken.Ledger.SupplyAccounted.balance_le_issued,
                 ``Svm.FlatInput.bufferAfter_of_size,
                 ``Svm.AlignedOutput.fresh_result,
                 ``Svm.AlignedOutput.deserialize_slots,
                 ``Svm.BpfRun.returned_of_ok,
                 ``Svm.BpfRun.committed_slots,
                 ``Svm.run_exit_exitsInS_executor, ``Svm.Program.run_exit_accounts,
                 ``Svm.WordBalance.add_fits_of_le_sum,
                 ``Svm.Examples.PToken.SingleOwnerCall.outcome,
                 ``Svm.Examples.PToken.SingleOwnerCall.preserves_supply,
                 ``Svm.Examples.PToken.SelfTransfer.reaches_alias,
                 ``Svm.Examples.PToken.SelfTransfer.execute,
                 ``Svm.Examples.PToken.SelfTransfer.topLevel,
                 ``Svm.Examples.PToken.SingleSelfCall.outcome,
                 ``Svm.Examples.PToken.CoveredTransfer.execute,
                 ``Svm.Examples.PToken.TransferBatchCall.authorized,
                 ``Svm.Examples.PToken.TransferBatchCall.outcome,
                 ``Svm.Examples.PToken.checkTransferBatch_sound,
                 ``Svm.Examples.PToken.Ledger.CoveredTxn.of_checked,
                 ``Svm.Examples.PToken.TransferBatch.balance,
                 ``Svm.Examples.PToken.TransferBatch.frame,
                 ``Svm.Examples.PToken.TransferBatch.untouched,
                 ``Svm.Examples.PToken.Ledger.executeBlockTxns_preserves,
                 ``Svm.Examples.PToken.Ledger.BalancesAccounted.balance_sum,
                 ``Svm.Examples.PToken.OwnerTransfer.rejection_guards] do
    for ax in ← collectAxioms claim do
      unless allowed.contains ax do
        throwError "{claim} depends on an unexpected axiom {ax}"
