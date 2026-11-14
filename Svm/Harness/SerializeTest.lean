import Svm.Harness.InstrCtx
import Svm.Harness.FdHash

/-!
# `vm_serialization` fixtures

Oracle for `serializeParameters`: the fixture records whether
serialization failed, a hash of the serialized buffer, the input memory
regions and the per-account address metadata.
Firedancer side: `fd_solfuzz_pb_vm_serialize_run`
(`src/flamenco/runtime/tests/fd_vm_harness.c`).
-/

namespace Svm.Harness.SerializeTest

/-- Mismatch descriptions for one fixture file (empty = pass). -/
def check (bytes : ByteArray) : Except String (Array String) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  let some out := fx.sub 3 | throw "bad output"
  let env ← (← parseInstrCtx input).toEnv
  let res := serializeParameters env.serializeCfg (← env.pushed) env.instr env.isDeprecated
  let expErr := out.bool 1
  match res with
  | .error e =>
    pure (if expErr then #[] else #[s!"unexpected error {repr e}"])
  | .ok sr =>
    if expErr then return #["expected an error"]
    let mut errs : Array String := #[]
    let h := (fdHash 0 sr.buffer).toNat
    if h ≠ out.nat 2 then errs := errs.push s!"buffer hash {h} ≠ {out.nat 2} (size {sr.buffer.size})"
    let some regs := out.subs 3 | throw "bad regions"
    if regs.size ≠ sr.regions.size then
      errs := errs.push s!"{sr.regions.size} regions, expected {regs.size}"
    else
      for i in [0:regs.size] do
        let r := sr.regions[i]!
        let e := regs[i]!
        let got := (inputRegionStart.toNat + r.vaddrOffset, r.regionSz, r.writable)
        let exp := (e.nat 1, e.nat 2, e.bool 3)
        if got ≠ exp then errs := errs.push s!"region {i}: {got} ≠ {exp}"
    let some metas := out.subs 4 | throw "bad metas"
    if metas.size ≠ sr.metas.size then
      errs := errs.push s!"{sr.metas.size} account metas, expected {metas.size}"
    else
      for i in [0:metas.size] do
        let m := sr.metas[i]!
        let e := metas[i]!
        let got := (m.originalDataLen, m.vmDataAddr, m.vmKeyAddr, m.vmLamportsAddr, m.vmOwnerAddr)
        let exp := (e.nat 1, e.nat 2, e.nat 3, e.nat 4, e.nat 5)
        if got ≠ exp then errs := errs.push s!"account meta {i}: {got} ≠ {exp}"
    pure errs

end Svm.Harness.SerializeTest
