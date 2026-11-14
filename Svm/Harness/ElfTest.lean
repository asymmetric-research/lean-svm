import Svm.Harness.InstrCtx
import Svm.Harness.FdHash

/-!
# `elf_loader` fixtures

Firedancer side: `fd_solfuzz_pb_elf_loader_run`
(`src/flamenco/runtime/tests/fd_elf_harness.c`).  Compared: the error code,
and on success a hash of the read-only region, the text size and offset,
the entry pc and a hash of the sorted call destinations (entry included).
-/

namespace Svm.Harness.ElfTest

def u64Bytes (xs : List Nat) : ByteArray :=
  xs.foldl (fun acc x => acc ++ storeLE (ByteArray.mk (Array.replicate 8 0)) 0 x 8) ByteArray.empty

def check (bytes : ByteArray) : Except String (Array String) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  let some out := fx.sub 3 | throw "bad output"
  let elf := input.bytes 1
  -- Without a feature set, Firedancer's harness leaves every feature
  -- active (zero activation slot).
  let feats ← if input.has 2 then
      match input.sub 2 with
      | some m => parseFeatures m
      | none => throw "bad features"
    else pure FeatureSet.all
  let cfg := Elf.configFor feats (input.bool 3)
  let mut errs : Array String := #[]
  match Elf.load cfg elf with
  | .error e =>
    if out.nat 1 ≠ e.code then errs := errs.push s!"error {e.code} ({repr e}), expected {out.nat 1}"
  | .ok l =>
    if out.nat 1 ≠ 0 then return #[s!"loaded, expected error {out.nat 1}"]
    let rh := (fdHash 0 (l.image.extract 0 l.rodataSz)).toNat
    if rh ≠ out.nat 2 then errs := errs.push s!"rodata hash differs (rodata_sz {l.rodataSz})"
    if l.textCnt ≠ out.nat 3 then errs := errs.push s!"text_cnt {l.textCnt} ≠ {out.nat 3}"
    if l.textOff ≠ out.nat 4 then errs := errs.push s!"text_off {l.textOff} ≠ {out.nat 4}"
    if l.entryPc ≠ out.nat 5 then errs := errs.push s!"entry_pc {l.entryPc} ≠ {out.nat 5}"
    let dests := if l.version.stricterElfHeaders then []
      else (l.entryPc :: l.calldests.filter (· ≠ l.entryPc)).mergeSort
    let ch := (fdHash 0 (u64Bytes dests)).toNat
    if ch ≠ out.nat 6 then errs := errs.push s!"calldests hash differs ({dests.length} dests)"
  return errs

end Svm.Harness.ElfTest
