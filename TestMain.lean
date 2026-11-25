import Svm.Test.Admission
import Svm.Test.AccountAliases
import Svm.Test.AccountRegions
import Svm.Test.AccountCodecs
import Svm.Test.Ed25519
import Svm.Test.EpochStake
import Svm.Test.BlockCapture
import Svm.Test.Observable
import Svm.Test.PairingTower
import Svm.Test.CurveSyscalls
import Svm.Test.EpochChain
import Svm.Test.Gap
import Svm.Test.SipHash
import Svm.Test.ZkElGamal

/-! The `lake test` driver. It runs the tests in `Svm/Test`, which need
nothing outside the repository. Lake builds the whole `SvmTest` library
first, so the axiom audits (`Svm.Test.Audit`, `Svm.Test.ExecAudit`) have
already passed by the time this runs.

    lake test                      # every test
    lake test -- Gap EpochChain.epoch -/

open Svm.Test

def tests : List (String × IO Unit) :=
  [("Admission", Admission.run),
   ("AccountAliases", AccountAliases.run),
   ("AccountRegions", AccountRegions.run),
   ("AccountCodecs", AccountCodecs.run),
   ("Ed25519", Ed25519.run),
   ("EpochStake", EpochStake.run),
   ("BlockCapture", BlockCapture.run),
   ("Observable", Observable.run),
   ("PairingTower", PairingTower.run),
   ("CurveSyscalls", CurveSyscalls.run),
   ("EpochChain.epoch", EpochChain.run "epoch"),
   ("EpochChain.resume", EpochChain.run "resume"),
   ("Gap", Gap.run),
   ("SipHash", SipHash.run),
   ("ZkElGamal", ZkElGamal.run)]

def main (args : List String) : IO UInt32 := do
  let unknown := args.filter fun a => !tests.any (·.1 == a)
  unless unknown.isEmpty do
    IO.eprintln s!"unknown tests {unknown}; available: {tests.map (·.1)}"
    return 2
  let selected := if args.isEmpty then tests else tests.filter (args.contains ·.1)
  let mut failed : Array String := #[]
  for (name, test) in selected do
    let start ← IO.monoMsNow
    try
      test
      IO.println s!"PASS {name} ({(← IO.monoMsNow) - start} ms)"
    catch e =>
      IO.eprintln s!"FAIL {name}: {e}"
      failed := failed.push name
  IO.println s!"{selected.length - failed.size} passed, {failed.size} failed"
  return if failed.isEmpty then 0 else 1
