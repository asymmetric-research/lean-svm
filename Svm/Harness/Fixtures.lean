/-!
# Fixture directory driver

Runs a per-file check over every `.fix` file below a directory and
summarises the result.  Fixtures are checked in parallel on Lean's task
pool, one task per fixture; the number of worker threads is the number of
cores unless `LEAN_NUM_THREADS` says otherwise.  Results are reported in
file order, so the output does not depend on scheduling.
-/

namespace Svm.Harness

partial def fixFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in (← dir.readDir) do
    if ← e.path.isDir then out := out ++ (← fixFiles e.path)
    else if e.path.extension == some "fix" then out := out.push e.path
  return out.qsort (·.toString < ·.toString)

structure Tally where
  total : Nat := 0
  failed : Nat := 0
  skipped : Nat := 0
  /-- Skipped fixtures by reason category (`unmodelled`, `baseline`, ...). -/
  byReason : List (String × Nat) := []

/-- Files read and handed to the task pool at a time; bounds how many
fixtures are in memory. -/
def parBatch : Nat := 512

/-- Apply a pure function to the contents of every file, in parallel,
keeping the order of `files`. -/
def parMapFiles (files : Array System.FilePath) (f : ByteArray → β) : IO (Array β) := do
  let mut out : Array β := Array.mkEmpty files.size
  let mut i := 0
  while i < files.size do
    let mut tasks : Array (Task β) := #[]
    for path in files.extract i (i + parBatch) do
      let bytes ← IO.FS.readBinFile path
      tasks := tasks.push (Task.spawn fun _ => f bytes)
    for t in tasks do
      out := out.push (← IO.wait t)
    i := i + parBatch
  return out

/-- `check` returns mismatches (`.ok #[]` = pass); `.error` = the fixture
could not be set up and is counted as skipped. -/
def runDir (name : String) (dir : System.FilePath)
    (check : ByteArray → Except String (Array String)) (showMax : Nat := 10) : IO Tally := do
  let files ← fixFiles dir
  let results ← parMapFiles files check
  let mut t : Tally := {}
  let mut shown := 0
  for f in files, r in results do
    t := { t with total := t.total + 1 }
    match r with
    | .error e =>
      let cat := (e.splitOn ":").headD e
      let n := (t.byReason.lookup cat).getD 0
      t := { t with skipped := t.skipped + 1
                    byReason := (cat, n + 1) :: t.byReason.filter (·.1 ≠ cat) }
      if shown < showMax then IO.eprintln s!"skip {f}: {e}"; shown := shown + 1
    | .ok errs =>
      if !errs.isEmpty then
        t := { t with failed := t.failed + 1 }
        if shown < showMax then
          IO.eprintln s!"FAIL {f}:"
          for e in errs.toList.take 6 do IO.eprintln s!"  {e}"
          shown := shown + 1
  let reasons := if t.byReason.isEmpty then ""
    else " (" ++ ", ".intercalate (t.byReason.reverse.map fun (c, n) => s!"{n} {c}") ++ ")"
  IO.println s!"{name}: {t.total} fixtures, {t.failed} mismatches, {t.skipped} skipped{reasons}"
  return t

end Svm.Harness
