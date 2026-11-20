import Svm.Harness.Gap
import Svm.Harness.InstrCtx
import Svm.Harness.FdHash

/-!
# `instr` fixtures

Executes one instruction the way Firedancer's harness does
(`fd_solfuzz_pb_instr_run`, `src/flamenco/runtime/tests/fd_instr_harness.c`)
and compares the effects: result code, custom error, compute units left,
every input account (lamports, data hash, executable, owner) and the
return data.

Fixtures whose execution reaches a part of the runtime the model does not
define yet are reported as skipped, with the reason.
-/

namespace Svm.Harness.InstrExec

def check (bytes : ByteArray) : Except String (Array String) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  let some out := fx.sub 3 | throw "bad output"
  let fctx ← parseInstrCtx input
  if !fctx.features.meetsBaseline then
    throw s!"baseline: fixture disables {repr fctx.features.baselineViolations}, active on mainnet"
  let env ← fctx.toEnv
  let execEnv ← fctx.execEnv
  let o := executeTopLevel execEnv env.txn env.instr env.cu 0
  let mut errs : Array String := #[]
  let (code, custom) ← match o.result with
    | .gap g => throw s!"unmodelled: {g}"
    | .ok () => pure (0, 0)
    | .error (.custom c) =>
      -- The harness does not report a precompile's custom error code.
      pure (InstrError.code (.custom c), if precompiles.contains fctx.programId then 0 else c.toNat)
    | .error e => pure (e.code, 0)
  if code ≠ out.nat 1 then
    errs := errs.push s!"result {code} ({repr o.result}), expected {out.nat 1}"
  if custom ≠ out.nat 2 then errs := errs.push s!"custom error {custom}, expected {out.nat 2}"
  if o.cu ≠ out.nat 4 then errs := errs.push s!"cu {o.cu}, expected {out.nat 4}"
  let rh := (solfuzzHash o.txn.returnData.data).toNat
  if rh ≠ out.nat 6 then errs := errs.push "return data hash differs"
  -- Accounts: the instruction's view if in the message, else the input.
  let clearData := env.features.active .virtual_address_space_adjustments && o.cu == 0 && code ≠ 0
  let some expAccts := out.subs 3 | throw "bad accounts"
  if expAccts.size ≠ fctx.accounts.size then
    errs := errs.push s!"{expAccts.size} accounts in effects, {fctx.accounts.size} in input"
  for j in [0:min expAccts.size fctx.accounts.size] do
    let a := fctx.accounts[j]!
    let e := expAccts[j]!
    let (lamports, data, executable, owner) :=
      match o.txn.keys.findIdx? (· = a.address) with
      | some i =>
        let acc := o.txn.accounts[i]!
        (acc.lamports, acc.data, acc.executable, acc.owner)
      | none => (a.lamports, a.data.getD ByteArray.empty, a.executable, a.owner)
    let dh := if clearData then 0 else (solfuzzHash data).toNat
    if lamports ≠ e.nat 2 then errs := errs.push s!"account {j}: lamports {lamports} ≠ {e.nat 2}"
    if dh ≠ e.nat 8 then errs := errs.push s!"account {j}: data hash differs (len {data.size})"
    if executable ≠ e.bool 4 then errs := errs.push s!"account {j}: executable differs"
    if owner.bytes ≠ e.bytes 6 then errs := errs.push s!"account {j}: owner differs"
  return errs

end Svm.Harness.InstrExec
