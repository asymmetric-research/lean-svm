import Svm.Harness.Gap
import Svm.Harness.InstrCtx
import Svm.Conformance.Observable

/-!
# `syscall` fixtures

Runs a single syscall the way Firedancer's harness does
(`fd_solfuzz_pb_syscall_run`, `src/flamenco/runtime/tests/fd_vm_harness.c`):

* the instruction context is built from the fixture and serialized into
  the input region with the fixture's features;
* rodata, the full stack and a heap of `heap_max` bytes are mapped; the
  heap and stack start with the given prefixes;
* registers r0-r11 are taken from the fixture and the named syscall is
  invoked on r1-r5.

Fixture outputs are exactly Firedancer's harness outputs.  Compared:
success, error kind, r0, compute units left, and hashes of heap, stack,
rodata and every input region.  The numeric error code is compared for
instruction errors only; the others are Firedancer-specific.
-/

namespace Svm.Harness.SyscallTest

def stackMaxBytes : Nat := stackMax

/-- Outcome of running the fixture, or `.error` when the fixture uses
something not modelled yet (it is then skipped). -/
def check (bytes : ByteArray) : Except String (Array String) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  let some out := fx.sub 3 | throw "bad output"
  let some vmCtx := input.sub 1 | throw "bad vm ctx"
  let some instrMsg := input.sub 2 | throw "bad instr ctx"
  let some inv := input.sub 3 | throw "bad invocation"
  let name := String.fromUTF8! (inv.bytes 1)
  let fctx ← parseInstrCtx instrMsg
  if !fctx.features.meetsBaseline then
    throw s!"baseline: fixture disables {repr fctx.features.baselineViolations}, active on mainnet"
  let env ← fctx.toEnv
  let execEnv ← fctx.execEnv
  let sysvars := execEnv.sysvars
  let some sc := Sys.byName? (executeInstr execEnv) name
    | throw s!"unmodelled: syscall {name}"
  let heapMax := vmCtx.nat 1
  if heapMax > 256 * 1024 then throw "heap_max too large"
  let some ver := SbpfVersion.ofNat? (vmCtx.nat 24) | throw "bad sbpf version"
  let rd : ReturnData :=
    match vmCtx.sub 23 with
    | some r =>
      { programId := (Pubkey.ofBytes? (r.bytes 1)).getD Pubkey.zero, data := r.bytes 2 }
    | none => {}
  let txn := { (← env.pushed) with returnData := rd }
  let cfg := env.serializeCfg
  let sr ← match serializeParameters cfg txn env.instr env.isDeprecated with
    | .ok sr => pure sr
    | .error e => throw s!"serialization failed: {repr e}"
  let prefixInto (size : Nat) (pre : ByteArray) : ByteArray :=
    let z := ByteArray.mk (Array.replicate size 0)
    pre.copySlice 0 z 0 (min pre.size size)
  let mem : Memory :=
    { rodata := vmCtx.bytes 2
      stack := prefixInto stackMaxBytes (inv.bytes 3)
      heap := prefixInto heapMax (inv.bytes 2)
      input := sr.inputRegions txn env.instr }
  let regs : Vector U64 16 := Vector.ofFn fun i =>
    if i.val < 12 then UInt64.ofNat (vmCtx.nat (6 + i.val)) else 0
  let vm : VmState := { reg := regs, pc := 0, frames := [], mem, cu := env.cu }
  let memCfg : MemCfg :=
    { lowerRodata := ver.lowerRodataVaddr
      stackGaps := ver.stackFrameGaps && !cfg.vasAdjust
      vasAdjust := cfg.vasAdjust }
  let ctx : InvokeCtx :=
    { features := env.features, txn, instr := env.instr, isDeprecated := env.isDeprecated
      sysvars, epochStakes := execEnv.epochStakes, accMetas := sr.metas, regions := sr.regions }
  let (sysRes, s) := Sys.invoke sc { vm, ctx, memCfg }
  let got ← (Conformance.observeSyscall sysRes s).mapError fun g => s!"unmodelled: {g}"
  let mut errs : Array String := #[]
  let fault := Conformance.syscallFault? (out.nat 1) (out.nat 12)
  if got.fault ≠ fault then errs := errs.push s!"syscall fault {repr got.fault}, expected {repr fault}"
  if got.r0 ≠ out.nat 2 then errs := errs.push s!"r0 {got.r0} ≠ {out.nat 2}"
  if got.cu ≠ out.nat 3 then errs := errs.push s!"cu {got.cu} ≠ {out.nat 3}"
  if got.heapHash ≠ out.nat 13 then errs := errs.push "heap hash differs"
  if got.stackHash ≠ out.nat 14 then errs := errs.push "stack hash differs"
  if got.rodataHash ≠ out.nat 15 then errs := errs.push "rodata hash differs"
  if got.frames ≠ out.nat 7 then errs := errs.push "frame count differs"
  let some expRegions := out.subs 11 | throw "bad regions"
  let expR := expRegions.map fun r => (r.nat 1, r.nat 4, r.bool 3)
  if got.regions ≠ expR then
    errs := errs.push s!"input regions differ: got {got.regions}, expected {expR}"
  return errs

end Svm.Harness.SyscallTest
