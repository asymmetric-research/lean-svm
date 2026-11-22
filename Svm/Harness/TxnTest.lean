import Svm.Harness.Gap
import Svm.Harness.InstrCtx
import Svm.Conformance.Observable

/-!
# `txn` fixtures

Executes one transaction the way Firedancer's harness does
(`fd_solfuzz_pb_txn_run`, `src/flamenco/runtime/tests/fd_txn_harness.c`) and
compares what it reports (`create_txn_result_protobuf_from_txn`): whether
the transaction was included, the error, fees, compute units, loaded data
size, return data, the writable accounts after execution and the rollback
accounts of a failed transaction.

The harness serializes the message and parses it again; transactions the
parser rejects have no effects and are skipped here.
-/

namespace Svm.Harness.TxnTest

private def expSummary (m : Pb.Msg) : Conformance.KeyedAccount :=
  (m.bytes 1, accountEffects m)

/-- The transaction of a `SanitizedTransaction` message, as the harness
serializes it. -/
def parseTxn (txm : Pb.Msg) : Except String Txn := do
  let some msg := txm.sub 1 | throw "bad message"
  let some hdr := msg.sub 2 | throw "bad header"
  let version := match msg.nat 8 with | 0 => TxnVersion.v0 | 1 => .legacy | _ => .v1
  let keys ← (msg.bytesAll 3).mapM fun b =>
    match Pubkey.ofBytes? b with | some k => pure k | none => throw "bad account key"
  let some ixs := msg.subs 6 | throw "bad instructions"
  let some lks := msg.subs 7 | throw "bad lookups"
  let lookups ← lks.mapM fun l =>
    match Pubkey.ofBytes? (l.bytes 1) with
    | some key => pure ({ key, writable := (l.varints 2).map (· % 256)
                          readonly := (l.varints 3).map (· % 256) } : TableLookup)
    | none => throw "bad lookup key"
  let v1 ← match msg.sub 9 with
    | some c => pure ({ priorityFee := if c.has 1 then some (c.nat 1) else none
                        computeUnitLimit := if c.has 2 then some (c.nat 2) else none
                        loadedAccountsDataSizeLimit := if c.has 3 then some (c.nat 3) else none
                        heapSize := if c.has 4 then some (c.nat 4) else none } : V1Config)
    | none => throw "bad v1 config"
  let nrs := hdr.nat 1 % 256
  let tx : Txn :=
    { version
      numSignatures := if version = .v1 then max 1 nrs else max 1 (min 127 nrs)
      numReadonlySigned := hdr.nat 2 % 256, numReadonlyUnsigned := hdr.nat 3 % 256
      staticKeys := keys
      recentBlockhash := let h := msg.bytes 5; if h.size = 32 then h else ByteArray.mk (Array.replicate 32 0)
      instrs := ixs.map fun ix =>
        { programIdx := ix.nat 1 % 256, accounts := (ix.varints 2).map (· % 256), data := ix.bytes 3 }
      lookups := if version = .legacy then #[] else lookups
      v1 }
  return tx

def check (bytes : ByteArray) : Except String (Array String) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  if !fx.has 3 then throw "noeffects: fixture has no effects"
  let some out := fx.sub 3 | throw "bad output"
  let some txm := input.sub 1 | throw "bad tx"
  let some bankm := input.sub 6 | throw "bad bank"
  let some fmsg := bankm.sub 7 | throw "bad features"
  let features ← parseFeatures fmsg
  if !features.meetsBaseline then
    throw s!"baseline: fixture disables {repr features.baselineViolations}, active on mainnet"
  -- Accounts: the first state of each key, if it holds lamports.
  let some acctMsgs := input.subs 2 | throw "bad accounts"
  let accts ← acctMsgs.mapM parseAcct
  let store (k : Pubkey) : Option Account :=
    match accts.find? (·.address = k) with
    | some a => if a.lamports = 0 then none else some a.toAccount
    | none => none
  let sysvars := accts.foldl (init := ({} : SysvarCache)) fun c a =>
    match a.data with
    | some d => if a.lamports = 0 then c else c.restoreOne a.address a.lamports d
    | none => c
  let some clock := sysvars.clock | throw "fixture lacks a valid clock"
  let some queue := bankm.subs 1 | throw "bad blockhash queue"
  let bank : Bank :=
    { features, slot := loadLE clock 0 8, sysvars, account := store
      epochStakes := .known (bankm.nat 4) none
      blockhashQueue := queue.map fun e => (e.bytes 1, e.nat 2) }
  let tx ← parseTxn txm
  let o ← (executeTxn bank tx).mapError fun g => s!"unmodelled: {g}"
  let got := Conformance.observeTxn features tx o
  let mut errs : Array String := #[]
  if got.execution.isSome ≠ out.bool 1 then
    errs := errs.push s!"executed {got.execution.isSome}, expected {out.bool 1} ({repr o.error})"
  if got.txnError ≠ out.nat 6 then errs := errs.push s!"txn error {got.txnError} ({repr o.error}), expected {out.nat 6}"
  if got.instruction.code ≠ out.nat 7 then
    errs := errs.push s!"instruction error {got.instruction.code} ({repr o.error}), expected {out.nat 7}"
  if got.instructionIndex ≠ out.nat 8 then errs := errs.push s!"instruction error index {got.instructionIndex}, expected {out.nat 8}"
  if got.instruction.custom ≠ out.nat 9 then errs := errs.push s!"custom error {got.instruction.custom}, expected {out.nat 9}"
  if got.loadedDataSize ≠ out.nat 13 then
    errs := errs.push s!"loaded accounts data size {got.loadedDataSize}, expected {out.nat 13}"
  let some fees := out.sub 12 | throw "bad fee details"
  if got.fees ≠ (fees.nat 1, fees.nat 2) then
    errs := errs.push s!"fees {got.fees}, expected {(fees.nat 1, fees.nat 2)}"
  if let some (units, rh) := got.execution then
    if units ≠ out.nat 11 then errs := errs.push s!"executed units {units}, expected {out.nat 11}"
    if rh ≠ out.nat 16 then errs := errs.push "return data hash differs"
  let some expMod := out.subs 14 | throw "bad modified accounts"
  if got.modified ≠ expMod.map expSummary then
    errs := errs.push s!"modified accounts differ: got {got.modified.map (·.2.lamports)}, expected {expMod.map (·.nat 2)}"
  let some expRb := out.subs 15 | throw "bad rollback accounts"
  if got.rollback ≠ expRb.map expSummary then
    errs := errs.push s!"rollback accounts differ: got {got.rollback.map (·.2.lamports)}, expected {expRb.map (·.nat 2)}"
  return errs

end Svm.Harness.TxnTest
