import Lean.Util.CollectAxioms
import ProofFunds.RuntimeFunds
import ProofFunds.NativeFlag

open Svm Svm.Examples.PToken.Any Svm.Examples.Elf.PToken

-- The bridge may inherit the upstream binary and bitvector certificates.
-- Its new arithmetic, serialization, and copy-back introduce no axioms.
open Lean in
run_cmd
  let core := #[``propext, ``Quot.sound, ``Classical.choice]
  for claim in #[``WordBalance.transfer, ``WordBalance.mint, ``WordBalance.burn,
                 ``WordBalance.add_fits_of_le_sum, ``Serialize.instructionFields,
                 ``FlatInput.bufferAfter_of_size, ``Executor.writeback_of_exit, ``AlignedOutput.deserialize_slots] do
    for ax in ← collectAxioms claim do
      unless core.contains ax do throwError "{claim} depends on {ax}"
  let certificates := #[``and_neg8_toNat, ``loaded_version, ``loaded_eq, ``listing, ``text_eq,
    ``call_fn_117, ``call_fn_7357, ``call_fn_7511, ``call_fn_11524, ``call_fn_11565,
    ``call_fn_11887, ``call_fn_12341, ``syscall_sol_log_, ``syscall_sol_panic_]
  for claim in #[``FundsInstruction.executed, ``FundsInstruction.executed_slots, ``FundsInstruction.framed,
                 ``FundsInstruction.hasEndpoints, ``FundsInstruction.data_lamports, ``loaded_eq] do
    for ax in ← collectAxioms claim do
      unless core.contains ax || certificates.any (fun c => (c ++ `_native).isPrefixOf ax) do
        throwError "{claim} depends on an unexpected axiom {ax}"

/-- The branch's literal is the actual input of its loader certificate. -/
example : (Elf.load (Elf.configFor Compiled.features false) elf).toOption = some loaded := loaded_eq

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the p-token ELF path")
  let bytes ← IO.FS.readBinFile file
  unless bytes == elf do
    throw (IO.userError "the pinned ELF differs from the literal used by the proofs")
  let account : Account := {data := bytes, lamports := 1, owner := Pubkey.bpfLoader, executable := true}
  unless decide (loadProgram Compiled.features account = some loaded) do
    throw (IO.userError "the loader and verifier did not select the certified p-token image")
  IO.println s!"Matched {bytes.size} ELF bytes and the verified image to the loader certificate"
