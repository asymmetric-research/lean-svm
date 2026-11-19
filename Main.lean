import Svm.Harness

open Svm Svm.Harness

/-- `s` without its last `k` characters. -/
def dropEnd (s : String) (k : Nat) : String := String.ofList (s.toList.take (s.length - k))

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
  | ["block-outcomes", path] => do
    -- What each transaction of a block fixture did in the model.
    match BlockTest.run (← IO.FS.readBinFile path) with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok r =>
      for (o, i) in r.o.results.zipIdx do
        IO.println s!"txn {i}: {reprStr o.stage} {reprStr o.error}"
      IO.println s!"valid {r.o.valid}"
      return 0
  | ["mainnet", dir] => do
    -- Blocks dumped from a ledger replay: `block-<slot>.blockctx` with its
    -- `block-<slot>.footer`.
    let names := (← System.FilePath.readDir dir).map (·.fileName) |>.filter (·.endsWith ".blockctx")
    let names := names.qsort (· < ·)
    let shown := ((← IO.getEnv "SVM_SHOW").bind String.toNat?).getD 12
    let par := ((← IO.getEnv "SVM_PAR").bind String.toNat?).getD 8
    let mut failed := 0
    let mut skipped := 0
    let mut rest := names.toList
    while !rest.isEmpty do
      let batch := rest.take par
      rest := rest.drop par
      let mut tasks := #[]
      for n in batch do
        let ctx ← IO.FS.readBinFile (dir ++ "/" ++ n)
        let side ← IO.FS.readBinFile (dir ++ "/" ++ (dropEnd n ".blockctx".length) ++ ".footer")
        let postPath := dir ++ "/" ++ (dropEnd n ".blockctx".length) ++ ".post"
        let post ← if ← System.FilePath.pathExists postPath then some <$> IO.FS.readBinFile postPath else pure none
        tasks := tasks.push (n, Task.spawn fun _ => MainnetBlock.check ctx side post)
      for (n, t) in tasks do
        match t.get with
        | .error e => skipped := skipped + 1; IO.eprintln s!"skip {n}: {e}"
        | .ok errs =>
          if errs.isEmpty then IO.println s!"ok {n}"
          else
            failed := failed + 1
            IO.eprintln s!"FAIL {n}:"
            for e in errs.toList.take shown do IO.eprintln s!"  {e}"
      (← IO.getStdout).flush
    IO.println s!"mainnet: {names.size} blocks, {failed} mismatches, {skipped} skipped"
    return if failed == 0 && skipped == 0 && names.size > 0 then 0 else 1
  | ["mainnet-chain", dir] => do
    -- Consecutive dumped blocks, each on the model's own state after the
    -- previous one.
    let names := (← System.FilePath.readDir dir).map (·.fileName) |>.filter (·.endsWith ".blockctx")
    let names := names.qsort (· < ·)
    let mut chain : Option MainnetBlock.Chain := none
    let mut failed := 0
    let mut done := 0
    for n in names do
      let ctx ← IO.FS.readBinFile (dir ++ "/" ++ n)
      let side ← IO.FS.readBinFile (dir ++ "/" ++ (dropEnd n ".blockctx".length) ++ ".footer")
      match MainnetBlock.chainStep chain ctx side with
      | .error e => IO.eprintln s!"stop at {n}: {e}"; break
      | .ok st =>
        done := done + 1
        chain := some st.chain
        if st.errs.isEmpty then IO.println s!"ok {n} (overlap {st.overlap} accounts, known {st.chain.known.size})"
        else
          failed := failed + 1
          IO.eprintln s!"FAIL {n} ({st.diverged} of {st.overlap} overlapping accounts differ):"
          for e in st.errs.toList.take 12 do IO.eprintln s!"  {e}"
      (← IO.getStdout).flush
    IO.println s!"mainnet-chain: {done} of {names.size} blocks, {failed} mismatches"
    return if failed == 0 && done == names.size && done > 0 then 0 else 1
  | ["mainnet-dup", ctxPath, sidePath] => do
    -- A dumped block with every transaction included twice: no copy may
    -- be executed.
    match MainnetBlock.dupCheck (← IO.FS.readBinFile ctxPath) (← IO.FS.readBinFile sidePath) with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok (counts, bad) =>
      for (w, n) in counts do IO.println s!"{n} copies {w}"
      for b in bad.toList.take 10 do IO.eprintln b
      IO.println s!"mainnet-dup: {bad.size} copies executed"
      return if bad.isEmpty then 0 else 1
  | ["mainnet-trace", ctxPath, sidePath, txDir] => do
    -- Find where a dumped block and the model part ways: `txDir` holds the
    -- transaction fixtures Firedancer dumped for the same slot.
    let mut pre : Std.HashMap ByteArray (Array AcctState) := {}
    for e in ← System.FilePath.readDir txDir do
      match MainnetBlock.fixturePre (← IO.FS.readBinFile e.path) with
      | .ok (sig, accts) => pre := pre.insert sig accts
      | .error err => IO.eprintln s!"{e.fileName}: {err}"
    IO.println s!"{pre.size} transaction fixtures"
    match MainnetBlock.traceBlock (← IO.FS.readBinFile ctxPath) (← IO.FS.readBinFile sidePath) pre with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok lines =>
      -- Differences first; the fixtures may cover only some transactions.
      for l in (lines.toList.filter (!·.endsWith "no fixture")).take 60 do IO.println l
      if (← IO.getEnv "SVM_TRACE_ALL").isSome then for l in lines do IO.println l
      IO.println s!"{lines.size} lines"
      return 0
  | ["bench", ctxPath, sidePath] => do
    -- Time one dumped mainnet block; JSON on standard output
    -- (`tools/bench/bench.py`).
    IO.println (← Bench.run (← IO.FS.readBinFile ctxPath) (← IO.FS.readBinFile sidePath))
    return 0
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
      let name := dropEnd (f.fileName.getD "") ".chain.fix".length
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
