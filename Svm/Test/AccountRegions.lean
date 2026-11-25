import Svm.Spec.Runtime.AccountRegions

namespace Svm.Test.AccountRegions

/-- Exercise the caller's mapping across an ownership transfer. Stale bytes
must neither grow copied accounts nor overwrite directly mapped accounts. -/
def run : IO Unit := do
  let data : ByteArray := ⟨#[0, 0]⟩
  let account : Account := ⟨1, data, Pubkey.voteProgram, false⟩
  let t : TxnCtx := {keys := #[Pubkey.voteProgram, Pubkey.zero], accounts := #[account, account]}
  let instr : InstrInfo := ⟨0, #[⟨1, 0, true, false⟩], .empty⟩
  let readonly := {instr with accounts := #[⟨1, 0, false, false⟩]}
  let .error .readonlyDataModified := t.writeDataAt readonly 0 9 ⟨#[7]⟩
    | throw (IO.userError "native overwrite checked bounds before borrow")
  let .error .executableAccountNotRentExempt := t.setExecutable readonly 0 (fun _ => 2) false
    | throw (IO.userError "unchanged executable flag bypassed rent")
  let .error .executableModified := t.setExecutable readonly 0 (fun _ => 1) false
    | throw (IO.userError "unchanged executable flag bypassed writability")
  let .ok transferred := t.setOwner instr 0 Pubkey.systemProgram | throw (IO.userError "transfer failed")
  for direct in [false, true] do
    for deprecated in [false, true] do
      let .ok ro := serializeParameters ⟨true, direct, false⟩ t readonly deprecated
        | throw (IO.userError "readonly serialization failed")
      let some k := ro.regions.findIdx? (·.account == some 0) | throw (IO.userError "missing readonly descriptor")
      let some rr := (ro.inputRegions t readonly)[k]? | throw (IO.userError "missing readonly VM region")
      if rr.writable then throw (IO.userError "serializer granted a readonly borrow")
      let .ok sr := serializeParameters ⟨true, direct, false⟩ t instr deprecated
        | throw (IO.userError "serialization failed")
      let some j := sr.regions.findIdx? (·.account == some 0) | throw (IO.userError "missing account region")
      let mem : Memory := ⟨.empty, .empty, .empty, sr.inputRegions t instr, 0⟩
      let some r := mem.input[j]? | throw (IO.userError "missing VM region")
      unless r.writable do throw (IO.userError "owner did not get a writable mapping")
      let stale := {mem with input := mem.input.modify j fun x => {x with data := ⟨#[7, 8, 9]⟩}}
      let pulled := pullAccounts sr.regions instr transferred stale
      unless pulled.accounts[1]!.data == data do throw (IO.userError "stale borrow changed account data")
      let resumed := pushAccounts sr.regions instr transferred stale
      let some live := resumed.input[j]? | throw (IO.userError "lost caller mapping")
      unless !live.writable && live.data.size == data.size do throw (IO.userError "stale caller mapping after CPI")
      let owned := pullAccounts sr.regions instr t stale
      let expected : ByteArray := if direct then ⟨#[7, 8, 9]⟩ else ⟨#[0, 0, 0]⟩
      unless owned.accounts[1]!.data == expected do throw (IO.userError "owned mapping lost its data or growth")

end Svm.Test.AccountRegions
