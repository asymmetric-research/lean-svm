/-!
# Fixture directory driver

Runs a per-file check over every `.fix` file below a directory and
summarises the result.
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

/-- `check` returns mismatches (`.ok #[]` = pass); `.error` = the fixture
could not be set up and is counted as skipped. -/
def runDir (name : String) (dir : System.FilePath)
    (check : ByteArray → Except String (Array String)) (showMax : Nat := 10) : IO Tally := do
  let files ← fixFiles dir
  let mut t : Tally := {}
  let mut shown := 0
  for f in files do
    t := { t with total := t.total + 1 }
    match check (← IO.FS.readBinFile f) with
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
