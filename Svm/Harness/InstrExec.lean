import Svm.Harness.Gap
import Svm.Harness.InstrCtx
import Svm.Conformance.Observable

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
  let inputs := fctx.accounts.map fun a => (a.address, a.toAccount)
  let got ← (Conformance.observeInstr env.features fctx.programId inputs o).mapError fun g => s!"unmodelled: {g}"
  let mut errs : Array String := #[]
  if got.result.code ≠ out.nat 1 then
    errs := errs.push s!"result {got.result.code} ({repr o.result}), expected {out.nat 1}"
  if got.result.custom ≠ out.nat 2 then errs := errs.push s!"custom error {got.result.custom}, expected {out.nat 2}"
  if got.cu ≠ out.nat 4 then errs := errs.push s!"cu {got.cu}, expected {out.nat 4}"
  if got.returnDataHash ≠ out.nat 6 then errs := errs.push "return data hash differs"
  let some expAccts := out.subs 3 | throw "bad accounts"
  if expAccts.size ≠ got.accounts.size then
    errs := errs.push s!"{expAccts.size} accounts in effects, {got.accounts.size} in input"
  for ((a, msg), j) in (got.accounts.zip expAccts).zipIdx do
    let e := accountEffects msg
    if a.lamports ≠ e.lamports then errs := errs.push s!"account {j}: lamports {a.lamports} ≠ {e.lamports}"
    if a.dataHash ≠ e.dataHash then errs := errs.push s!"account {j}: data hash differs"
    if a.executable ≠ e.executable then errs := errs.push s!"account {j}: executable differs"
    if a.owner ≠ e.owner then errs := errs.push s!"account {j}: owner differs"
  return errs

end Svm.Harness.InstrExec
