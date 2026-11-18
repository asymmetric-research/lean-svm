import Svm.Examples.PToken.SelfCode
import Svm.Harness.PToken

/-! Check the very same code predicate used by the entrypoint theorems on
the program returned by the modeled ELF loader and verifier. -/
open Svm Svm.Examples.PToken

def main (args : List String) : IO Unit := do
  let elf ← IO.FS.readBinFile (args.headD "examples/p-token/spl_p_token-1.0.0.so")
  let account : Account := { data := elf, lamports := 1, owner := Pubkey.bpfLoader, executable := true }
  let .ok info := Elf.lenientValidate elf | throw (IO.userError "Invalid v0 ELF text section")
  let some rp := readyProgram (Harness.PToken.features 0) account | throw (IO.userError "ELF load or verification failed")
  unless (Elf.Ehdr.read elf).entry == info.text.addr + 8 * rp.program.entryPc do
    throw (IO.userError "Loaded entrypoint differs from the ELF header")
  unless decide (OwnerCode.Matches rp.program) do
    throw (IO.userError "Loaded program does not satisfy the owner-transfer theorem's code predicate")
  unless decide (SelfCode.Matches rp.program) do
    throw (IO.userError "Loaded program does not satisfy the self-transfer theorem's code predicate")
  let suffix : List CodeBlock := ⟨5183, transferWords⟩ :: returnWords.map (fun (pc, word) => ⟨pc, #[word]⟩)
  let mut pcs : Std.HashSet Nat := {}
  for block in OwnerCode.ranges ++ suffix ++ SelfCode.ranges do
    for i in [:block.words.size] do
      let pc := block.start + i
      let word := block.words[i]!
      unless pc < info.textCnt && readU64LE elf (info.text.offset + 8*pc) == word &&
             rp.program.text[pc]? == some word do
        throw (IO.userError s!"Raw or relocated instruction word differs at PC {pc}")
      pcs := pcs.insert pc
  IO.println s!"Loaded owner-transfer and self-transfer predicates passed at PC {rp.program.entryPc} ({pcs.size} distinct raw and relocated words)"
