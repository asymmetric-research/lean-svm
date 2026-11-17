import Svm.Harness

open Svm Svm.Harness

def usage : String :=
  "usage: svm-test instr <firedancer>/src/flamenco/vm/instr_test\n" ++
  "       svm-test vmdiff <cases> <expected>\n" ++
  "       svm-test serialize <test-vectors>/vm_serialization/fixtures\n" ++
  "       svm-test syscall <test-vectors>/syscall/fixtures\n" ++
  "       svm-test elf <test-vectors>/elf_loader/fixtures\n" ++
  "       svm-test instrfx <test-vectors>/instr/fixtures/<dir>\n" ++
  "       svm-test txn <test-vectors>/txn/fixtures\n" ++
  "       svm-test block <test-vectors>/block/fixtures"

def runVmDiff (cases expected : System.FilePath) : IO UInt32 := do
  let (n, errs) ← VmDiff.runFiles cases expected
  for e in errs.toList.take 10 do IO.eprintln e
  IO.println s!"vmdiff: {n} cases, {errs.size} mismatches"
  return if errs.isEmpty && n > 0 then 0 else 1

def runInstr (dir : System.FilePath) : IO UInt32 := do
  let mut total := 0
  let mut failed := 0
  for (v, sub, files) in InstrTest.suites do
    for f in files do
      let path := dir / sub / s!"{f}.instr"
      let (n, errs) ← InstrTest.runFile v path
      total := total + n
      failed := failed + errs.size
      for e in errs.toList.take 20 do IO.eprintln e
      if errs.size > 20 then IO.eprintln s!"... {errs.size - 20} more in {path}"
      IO.println s!"{sub}/{f}.instr: {n} fixtures, {errs.size} mismatches"
  IO.println s!"total: {total} fixtures, {failed} mismatches"
  return if failed == 0 && total > 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["instr", dir] => runInstr dir
  | ["vmdiff", cases, expected] => runVmDiff cases expected
  | ["syscall", dir] => do
    let t ← runDir "syscall" dir SyscallTest.check (showMax := 25)
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | ["elf", dir] => do
    let t ← runDir "elf_loader" dir ElfTest.check (showMax := 25)
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | ["instrfx", dir] => do
    let shown := ((← IO.getEnv "SVM_SHOW").bind String.toNat?).getD 30
    let t ← runDir "instr" dir InstrExec.check (showMax := shown)
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | ["txn", dir] => do
    let shown := ((← IO.getEnv "SVM_SHOW").bind String.toNat?).getD 30
    let t ← runDir "txn" dir TxnTest.check (showMax := shown)
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | ["block", dir] => do
    let shown := ((← IO.getEnv "SVM_SHOW").bind String.toNat?).getD 30
    let t ← runDir "block" dir BlockTest.check (showMax := shown)
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | ["blockdump", src, dst] => do
    -- Post-states of the block fixtures in `src`, for `gen_chain.py`.
    IO.FS.createDirAll dst
    let mut n := 0
    let files ← fixFiles src
    for f in files, r in ← parMapFiles files BlockTest.dump do
      if let .ok d := r then
        IO.FS.writeBinFile (System.FilePath.mk dst / (f.fileName.getD "x" ++ ".post")) d
        n := n + 1
    IO.println s!"{n} post-states"
    return 0
  | ["chain", blocks, chains] => do
    -- `executeBlocks` over a block fixture and the block `gen_chain.py`
    -- built on it (`<name>.chain.fix`).
    let mut total := 0
    let mut failed := 0
    let mut skipped := 0
    for f in ← fixFiles chains do
      let name := (f.fileName.getD "").dropRight ".chain.fix".length
      let first := System.FilePath.mk blocks / name
      if !(← first.pathExists) then continue
      total := total + 1
      match BlockTest.checkChain (← IO.FS.readBinFile first) (← IO.FS.readBinFile f) with
      | .error e => skipped := skipped + 1; if skipped ≤ 5 then IO.eprintln s!"skip {f}: {e}"
      | .ok errs =>
        if !errs.isEmpty then
          failed := failed + 1
          if failed ≤ 5 then IO.eprintln s!"FAIL {f}: {errs}"
    IO.println s!"chain: {total} pairs, {failed} mismatches, {skipped} skipped"
    return if failed == 0 && total > 0 then 0 else 1
  | ["serialize", dir] => do
    let t ← runDir "vm_serialization" dir SerializeTest.check
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | _ => IO.eprintln usage; return 2
