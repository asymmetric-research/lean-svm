import Svm.Harness.InstrCtx
import Svm.Harness.FdHash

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

def acctSummary (key : Pubkey) (a : Account) : ByteArray × Nat × Nat × Bool × ByteArray :=
  (key.bytes, a.lamports, (solfuzzHash a.data).toNat, a.executable, a.owner.bytes)

def expSummary (m : Pb.Msg) : ByteArray × Nat × Nat × Bool × ByteArray :=
  (m.bytes 1, m.nat 2, m.nat 8, m.bool 4, m.bytes 6)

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
    | some a => if a.lamports = 0 then none else
        some { lamports := a.lamports, data := a.data.getD ByteArray.empty, owner := a.owner
               executable := a.executable }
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
  let o := executeTxn bank tx
  if let some gap := o.unmodelled then throw s!"unmodelled: {gap}"
  -- Compare.
  let mut errs : Array String := #[]
  let executed : Bool := o.stage != .rejected
  if executed ≠ out.bool 1 then errs := errs.push s!"executed {executed}, expected {out.bool 1} ({repr o.error})"
  let code := (o.error.map (·.code)).getD 0
  if code ≠ out.nat 6 then errs := errs.push s!"txn error {code} ({repr o.error}), expected {out.nat 6}"
  let (ie, idx, custom) := match o.error with
    | some (.instructionError i (.custom c)) =>
      -- The harness does not report a precompile's custom error code.
      let byPrecompile := ((tx.instrs[i]?.bind fun ix => o.keys[ix.programIdx]?).map
        precompiles.contains).getD false
      (26, i, if byPrecompile && executed then 0 else c.toNat)
    | some (.instructionError i e) => (e.code, i, 0)
    | _ => (0, 0, 0)
  if ie ≠ out.nat 7 then errs := errs.push s!"instruction error {ie} ({repr o.error}), expected {out.nat 7}"
  if idx ≠ out.nat 8 then errs := errs.push s!"instruction error index {idx}, expected {out.nat 8}"
  if custom ≠ out.nat 9 then errs := errs.push s!"custom error {custom}, expected {out.nat 9}"
  if o.loadedAccountsDataSize ≠ out.nat 13 then
    errs := errs.push s!"loaded accounts data size {o.loadedAccountsDataSize}, expected {out.nat 13}"
  let charged : Bool := o.stage == .feesOnly || o.stage == .executed
  let some fees := out.sub 12 | throw "bad fee details"
  let gotFees := if charged then (o.signatureFee, o.priorityFee) else (0, 0)
  if gotFees ≠ (fees.nat 1, fees.nat 2) then
    errs := errs.push s!"fees {gotFees}, expected {(fees.nat 1, fees.nat 2)}"
  if executed then
    let units := o.budget.unitLimit - o.computeUnitsLeft
    if units ≠ out.nat 11 then errs := errs.push s!"executed units {units}, expected {out.nat 11}"
    let rh := (solfuzzHash o.returnData.data).toNat
    if rh ≠ out.nat 16 then errs := errs.push "return data hash differs"
  -- Writable accounts after execution.
  let some expMod := out.subs 14 | throw "bad modified accounts"
  let clear := features.active .virtual_address_space_adjustments && o.computeUnitsLeft == 0
    && o.error.isSome
  let gotMod := if o.stage = .executed then
      (Array.range o.keys.size).filterMap fun i =>
        if o.writable.getD i false then
          let s := acctSummary o.keys[i]! o.after[i]!
          some (if clear then (s.1, s.2.1, 0, s.2.2.2) else s)
        else none
    else #[]
  if gotMod ≠ expMod.map expSummary then
    errs := errs.push s!"modified accounts differ ({gotMod.size} vs {expMod.size}): got {gotMod.map (·.2.1)}, expected {(expMod.map expSummary).map (·.2.1)}"
  -- Fee payer and nonce account of a transaction that failed.
  let some expRb := out.subs 15 | throw "bad rollback accounts"
  let gotRb := if charged && o.error.isSome then
      let payer := if (o.nonce.map (·.index)) = some 0 then #[]
        else #[acctSummary o.keys[0]! { o.before[0]! with lamports := o.feePayerLamports }]
      let nonce := match o.nonce with
        | some n =>
          let b := o.before[n.index]!
          #[acctSummary o.keys[n.index]!
            { b with data := n.advancedData
                     lamports := if n.index = 0 then o.feePayerLamports else b.lamports }]
        | none => #[]
      payer ++ nonce
    else #[]
  if gotRb ≠ expRb.map expSummary then
    errs := errs.push s!"rollback accounts differ: got {gotRb.map (·.2.1)}, expected {(expRb.map expSummary).map (·.2.1)}"
  return errs

end Svm.Harness.TxnTest
