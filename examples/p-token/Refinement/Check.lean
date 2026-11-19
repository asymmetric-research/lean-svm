import Lean.Util.CollectAxioms
import Refinement.LiveAccounts

open Svm.Examples.PToken.Pinned

-- The general VM and writeback proofs must check in the kernel. The closed
-- ELF, listing and opcode certificates use Lean's compiled evaluator.
open Lean ProofVM ProofVM.Examples.Elf.PToken in
run_cmd
  let core := #[``propext, ``Quot.sound, ``Classical.choice]
  for claim in #[``Svm.VMRefinement.run_exit, ``Svm.VMRefinement.serialized, ``program_eq,
                 ``Svm.BpfRun.committed_slots, ``Svm.Program.run_exit_accounts, ``Svm.VMRefinement.SerializedInput.aliases,
                 ``Svm.VMRefinement.framed_bystander, ``bank_balances] do
    for ax in ← collectAxioms claim do
      unless core.contains ax do throwError "{claim} depends on {ax}"
  let certificates := #[``and_neg8_toNat, ``listing, ``text_eq, ``call_fn_117, ``call_fn_7357,
    ``call_fn_7511, ``call_fn_11524, ``call_fn_11565, ``call_fn_11887, ``call_fn_12341,
    ``syscall_sol_log_, ``syscall_sol_panic_, ``load_verified, ``covered, ``syscall_table]
  for claim in #[``ready_verified, ``returned_onSuccess, ``executed, ``committed, ``committed_balances, ``committed_frame, ``committed_accounted, ``committed_live] do
    for ax in ← collectAxioms claim do
      unless core.contains ax || certificates.any (fun cert => (cert ++ `_native).isPrefixOf ax) do
        throwError "{claim} depends on an unexpected axiom {ax}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected p-token ELF")
  let file ← IO.FS.readBinFile path
  unless file == Legacy.elf do throw (IO.userError "the program bytes differ from the certified ELF")
  IO.println s!"Checked main's loader, VM, six bank balance effects and bystander accounts against {file.size} ELF bytes"
