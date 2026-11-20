import Svm.Harness.Gap
import Svm.Harness.InstrCtx
import Svm.Harness.FdHash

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

/-- Hash of the contents of each input region, as in
`fd_solfuzz_vm_load_from_input_regions`. -/
def regionSummary (m : Memory) : Array (Nat × Nat × Bool) :=
  m.input.map fun r => (r.vaddrOffset, (solfuzzHash r.data).toNat, r.writable)

def errKindNum : SyscallErr → Nat
  | .accessViolation .. => 1
  | .syscall => 2
  | .instr _ => 3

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
  -- The harness pops the instruction afterwards; an unbalanced instruction
  -- is reported if the syscall itself succeeded.
  let res : Except SyscallErr Unit ← match sysRes, s.ctx.txn.pop.2 with
    | .ok (), .error e => pure (.error (.instr e))
    | .ok (), _ => pure (.ok ())
    | .error (.failed e), _ => pure (.error e)
    | .error (.gap g), _ => throw s!"unmodelled: {g}"
  -- Compare.
  let mut errs : Array String := #[]
  let expErr := out.nat 1 != 0
  let gotErr := res.toBool == false
  if expErr ≠ gotErr then
    errs := errs.push s!"error: expected {expErr}, got {gotErr} ({repr res})"
  match res with
  | .error k =>
    if expErr ∧ out.nat 12 ≠ errKindNum k then
      errs := errs.push s!"error kind {out.nat 12} ≠ {errKindNum k} ({repr k})"
    -- Instruction errors have the same numbers everywhere.
    if let .instr e := k then
      if expErr ∧ out.nat 12 = 3 ∧ out.nat 1 ≠ e.code then
        errs := errs.push s!"instruction error {e.code} ({repr e}), expected {out.nat 1}"
  | .ok () => pure ()
  let r0 := if gotErr then 0 else (s.vm.getReg 0).toNat
  if r0 ≠ out.nat 2 then errs := errs.push s!"r0 {r0} ≠ {out.nat 2}"
  if s.vm.cu ≠ out.nat 3 then errs := errs.push s!"cu {s.vm.cu} ≠ {out.nat 3}"
  let hh := (solfuzzHash s.vm.mem.heap).toNat
  if hh ≠ out.nat 13 then errs := errs.push "heap hash differs"
  let sh := (solfuzzHash s.vm.mem.stack).toNat
  if sh ≠ out.nat 14 then errs := errs.push "stack hash differs"
  let rh := (solfuzzHash s.vm.mem.rodata).toNat
  if rh ≠ out.nat 15 then errs := errs.push "rodata hash differs"
  if out.nat 7 ≠ 0 then errs := errs.push "frame count"
  let some expRegions := out.subs 11 | throw "bad regions"
  let gotRegions := if sysRes.toBool == false && cfg.vasAdjust then #[] else regionSummary s.vm.mem
  let expR := expRegions.map fun r => (r.nat 1, r.nat 4, r.bool 3)
  if gotRegions ≠ expR then
    errs := errs.push s!"input regions differ: got {gotRegions}, expected {expR}"
  return errs

end Svm.Harness.SyscallTest
