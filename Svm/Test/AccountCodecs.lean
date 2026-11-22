import Svm.Spec.Program.System

namespace Svm.Test.AccountCodecs
open Bytes (le zeros)

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

deriving instance BEq for System.Instruction

private def systemPayloads : IO Unit := do
  let base := Pubkey.voteProgram
  let owner := Pubkey.stakeProgram
  let seed := "seed".toUTF8
  let cases : Array System.Instruction := #[
    .createAccount 501 1024 owner, .assign owner, .transfer 501, .createAccountWithSeed base seed 501 1024 owner,
    .advanceNonceAccount, .withdrawNonceAccount 501, .initializeNonceAccount base, .authorizeNonceAccount owner,
    .allocate 1024, .allocateWithSeed base seed 1024 owner, .assignWithSeed base seed owner,
    .transferWithSeed 501 seed owner, .upgradeNonceAccount, .createAccountAllowPrefund 501 1024 owner]
  for (ix, tag) in cases.zipIdx do
    check (ix.encode.extract 0 4 == le 4 tag && System.decode ix.encode == some ix) s!"system payload {tag}"

def run : IO Unit := do
  systemPayloads

end Svm.Test.AccountCodecs
