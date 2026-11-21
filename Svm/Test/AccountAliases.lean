import Svm.Exec.Serialize

namespace Svm.Test.AccountAliases

private def arg (index : Nat) : InstrAccount := ⟨index, 0, false, false⟩

/-- Duplicate markers compare index bytes, but resolving a fresh account
uses the full index. Repeated aliases must keep pointing to the first row. -/
def run : IO Unit := do
  let account (data : ByteArray) : Account := ⟨1, data, Pubkey.zero, false⟩
  let t : TxnCtx := {
    keys := #[Pubkey.zero, Pubkey.voteProgram], accounts := #[account ⟨#[7]⟩, account ⟨#[8, 9]⟩] }
  let instr : InstrInfo := ⟨0, #[0, 1, 257, 513, 256].map arg, .empty⟩
  let cfg : SerializeCfg := ⟨false, false, false⟩
  for legacy in [true, false] do
    let .ok sr := serializeParameters cfg t instr legacy | throw (IO.userError "duplicate required a fresh account")
    let marker (pos : UInt8) := (ByteArray.mk #[pos]) ++ Svm.Serialize.zeros (if legacy then 0 else 7)
    let expected := marker 1 ++ marker 1 ++ marker 0
    -- The empty instruction's trailer is its 8-byte length and 32-byte program key.
    let stop := sr.buffer.size - 40
    unless sr.buffer.extract (stop - expected.size) stop == expected &&
        sr.preLens == #[1, 2, 0, 0, 0] &&
        sr.metas[2]!.vmKeyAddr == sr.metas[1]!.vmKeyAddr && sr.metas[3]!.vmKeyAddr == sr.metas[1]!.vmKeyAddr &&
        sr.metas[4]!.vmKeyAddr == sr.metas[0]!.vmKeyAddr do
      throw (IO.userError "wrong first-reference marker or metadata")
    let .error .notEnoughAccountKeys := serializeParameters cfg t { instr with accounts := #[arg 257, arg 1] } legacy
      | throw (IO.userError "fresh full-width index was truncated")

end Svm.Test.AccountAliases
