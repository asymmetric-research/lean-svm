import Svm.Spec.Txn.Execute
import Svm.Spec.Txn.Wire

namespace Svm.Test.Admission

private def bank : Bank :=
  { features := .ofList [], slot := 1, sysvars := { rentEntry := some ⟨{}, RentSysvar.encode {}⟩ }
    epochStakes := .unavailable, blockhashQueue := #[], account := fun _ => none }

private def request (data : ByteArray) (duplicate : Bool) : Txn :=
  let payer : Pubkey := ⟨⟨Array.replicate 32 7⟩, rfl⟩
  let keys := #[payer, Pubkey.computeBudgetProgram]
  { format := .legacy, numSignatures := 1, numReadonlySigned := 0, numReadonlyUnsigned := 1
    staticKeys := if duplicate then keys.push payer else keys
    recentBlockhash := ⟨Array.replicate 32 0⟩, instrs := #[⟨1, #[], data⟩] }

private def checkMessageFormats : IO Unit := do
  let legacy := request .empty false
  let emptyV0 := { legacy with format := .v0 #[] }
  let message := Bytes.le 1 128 ++ legacy.messageBytes ++ Bytes.le 1 0
  let some parsed := Wire.parse (Bytes.le 1 1 ++ Bytes.zeros 64 ++ message)
    | throw (IO.userError "could not parse v0 with zero lookup tables")
  unless parsed.txn == emptyV0 && emptyV0.messageBytes == message do
    throw (IO.userError "v0 with zero lookup tables lost its wire format")
  let .ok _ := legacy.admissionKeys bank | throw (IO.userError "legacy message required slot hashes")
  let .error .accountNotFound := emptyV0.admissionKeys bank
    | throw (IO.userError "v0 with zero lookup tables skipped the slot hashes check")

  let v0 := { legacy with format := .v0 #[⟨Pubkey.zero, #[0], #[]⟩] }
  let v1 := { legacy with format := .v1 {} }
  let loadSize (tx : Txn) :=
    (loadAccounts bank tx tx.staticKeys (tx.staticKeys.map fun _ => emptyAccount) 100000).1
  unless loadSize legacy == loadSize emptyV0 && loadSize legacy == loadSize v1 &&
      loadSize v0 == loadSize legacy + addressLookupTableBaseSize do
    throw (IO.userError "loaded-data charge disagrees with the message's lookup table count")

private def checkNonceVersions : IO Unit := do
  let authority := Pubkey.voteProgram
  let old := Bytes.le 32 17
  let recent := Bytes.le 32 23
  let b := { bank with blockhashQueue := #[(recent, 5000)] }
  let account (version : Nat) : Account :=
    { emptyAccount with lamports := 1, data := (System.NonceState.encode ⟨version, some (authority, old, 7)⟩).push 99 }
  let nonceKey : Pubkey := ⟨⟨Array.replicate 32 19⟩, rfl⟩
  let keys := #[authority, nonceKey, Pubkey.systemProgram]
  let tx := { request .empty false with
    staticKeys := keys, recentBlockhash := old
    instrs := #[⟨2, #[1, 0], System.Instruction.advanceNonceAccount.encode⟩] }
  let use := fun version => nonceUse b tx keys #[true, true, false] #[emptyAccount, account version, emptyAccount]
  if (use 0).isSome then throw (IO.userError "accepted a legacy nonce")
  let some n := use 1 | throw (IO.userError "current nonce with trailing bytes rejected")
  let expected := System.NonceState.encode ⟨1, some (authority, System.durableNonce recent, 5000)⟩
  unless n.index == 1 && n.advancedData == expected.push 99 do throw (IO.userError "incorrect advanced nonce")

  -- With the same missing payer, only the recent-blockhash path can be a no-op.
  let relaxed := { b with features := .ofList [.relax_fee_payer_constraint]
                          account := fun k => if k == nonceKey then some (account 1) else none }
  let ordinary := { tx with recentBlockhash := recent }
  let .ok (.noop _ .invalidAccountForFee) := executeTxn relaxed ordinary
    | throw (IO.userError "missing payer on recent blockhash did not produce a no-op")
  let seen := { relaxed with alreadyProcessed := fun _ => true }
  let .ok (.rejected .alreadyProcessed) := executeTxn seen ordinary
    | throw (IO.userError "duplicate transaction passed the status cache")
  let .ok (.rejected .invalidAccountForFee) := executeTxn seen tx
    | throw (IO.userError "durable nonce with missing payer must reach the fee check and reject")

private def checkLoadMeter : IO Unit := do
  let key (i : UInt8) : Pubkey := ⟨⟨Array.replicate 32 i⟩, rfl⟩
  let pd := key 5
  let program := { emptyAccount with
    lamports := 1, owner := Pubkey.bpfLoaderUpgradeable, data := LoaderState.encode (.program pd) }
  let keys := #[key 1, key 2, Pubkey.sysvarInstructions, key 3, key 4]
  let b := { bank with
    features := .ofList [.enable_tx_v1, .loaderv3_programdata_size_floor, .define_ltds_fee_only_semantics]
    blockhashQueue := #[(Bytes.zeros 32, 5000)]
    account := fun k => if k == key 1 then some { emptyAccount with lamports := 10000 }
                        else if k == key 2 || k == key 3 then some program else none }
  let load := fun (data : ByteArray) (limit : Nat) => executeTxn b
    { request .empty false with
      format := .v1 { loadedAccountsDataSizeLimit := some limit }, staticKeys := keys
      instrs := #[⟨4, #[], data⟩, ⟨4, #[], .empty⟩] }
  -- Payer (64), two programs (100 each), one shared absent ProgramData (109).
  let .ok (.feesOnly _ 373 .programAccountNotFound) :=
    load .empty 373 | throw (IO.userError "shared ProgramData charge or exact limit")
  let .ok (.feesOnly _ 372 .maxLoadedAccountsDataSizeExceeded) :=
    load .empty 372 | throw (IO.userError "program check ran before the meter")
  -- Offset overflow at the sysvar occurs before the second program's 100 bytes.
  let .ok (.feesOnly _ 273 .maxLoadedAccountsDataSizeExceeded) :=
    load (Bytes.zeros 65536) 373 | throw (IO.userError "lost partial size at instructions sysvar")

def run : IO Unit := do
  checkMessageFormats
  checkNonceVersions
  checkLoadMeter
  -- The same duplicate key competes with an error on either side of account checks.
  let truncated : ByteArray := ⟨#[1]⟩             -- RequestHeapFrame without its u32
  let badSize : ByteArray := ⟨#[1, 0, 4, 0, 0]⟩  -- well-formed request for only 1 KiB
  let .error (.instructionError 0 .invalidInstructionData) :=
      admitTxn bank (request truncated true) | throw (IO.userError "malformed instruction must beat duplicate key")
  let .error .accountLoadedTwice :=
      admitTxn bank (request badSize true) | throw (IO.userError "duplicate key must beat invalid heap size")
  let .error (.instructionError 0 .invalidInstructionData) :=
      admitTxn bank (request badSize false) | throw (IO.userError "invalid heap size must beat stale blockhash")

end Svm.Test.Admission
