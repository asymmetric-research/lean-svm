import Svm.Proof
import Svm.Examples.PToken.Accounting
import Svm.Examples.PToken.TransferBlock
import Svm.Examples.PToken.TransferWriteback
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
#print axioms Svm.TxnCtx.instrAcct?_after_setDataFromSlice
#print axioms Svm.Steps.then_exit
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
#print axioms Svm.Steps.run
