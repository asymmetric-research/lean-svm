import Svm.Harness.Gap
import Svm.Exec
import Svm.Spec

/-!
# Differential test against Firedancer's VM

Replays the cases produced by `tools/fd_oracle/gen.py` and compares the
model with the output of `tools/fd_oracle/fd_vm_oracle` (Firedancer's
`fd_vm_validate` + `fd_vm_exec_notrace`).  Unlike the single-instruction
vectors this exercises multi-instruction control flow, calls, and the
compute-unit accounting, including the units left after a fault.

Formats are documented in `tools/fd_oracle/fd_vm_oracle.c`.
-/

namespace Svm.Harness.VmDiff

def hexNat? (s : String) : Option Nat :=
  s.foldl (init := some 0) fun acc c =>
    acc.bind fun a =>
      if c.isDigit then some (a * 16 + (c.toNat - 48))
      else if 'a' ≤ c ∧ c ≤ 'f' then some (a * 16 + (c.toNat - 87))
      else none

def hexBytes? (s : String) : Option ByteArray :=
  if s == "-" then some ByteArray.empty
  else
    let cs := s.toList
    let rec go : List Char → ByteArray → Option ByteArray
      | [], acc => some acc
      | a :: b :: rest, acc => do
        let v ← hexNat? (String.ofList [a, b])
        go rest (acc.push (UInt8.ofNat v))
      | _, _ => none
    go cs ByteArray.empty

def toHex (b : ByteArray) : String :=
  if b.size = 0 then "-"
  else b.foldl (fun acc x =>
    let d := Nat.toDigits 16 x.toNat
    acc ++ String.ofList (if d.length < 2 then '0' :: d else d)) ""

def wordsToBytes (ws : Array U64) : ByteArray :=
  ws.foldl (fun acc w => storeLE (acc ++ ByteArray.mk (Array.replicate 8 0)) acc.size w.toNat 8)
    ByteArray.empty

/-- Run one case line; returns the result line in the oracle's format. -/
def runCase (line : String) : Except String String := do
  let toks := (line.splitOn " ").filter (· ≠ "")
  let num (s : String) : Except String Nat :=
    match hexNat? s with | some n => pure n | none => throw s!"bad number '{s}'"
  let (ver :: cu :: heap :: cnt :: rest) := toks | throw "short line"
  let some v := SbpfVersion.ofNat? (← num ver) | throw "bad version"
  let cu ← num cu
  let heap ← num heap
  let cnt ← num cnt
  if rest.length ≠ cnt + 13 then throw "wrong token count"
  let text ← (rest.take cnt).toArray.mapM fun s => do pure (UInt64.ofNat (← num s))
  let regs ← ((rest.drop cnt).take 12).toArray.mapM num
  let some input := hexBytes? (rest.getD (cnt + 12) "-") | throw "bad input hex"
  let p : Program :=
    { version := v, text, entryPc := 0, textOff := 0
      isCalldest := fun _ => true, isSyscall := fun _ => false, vasAdjust := false }
  let mem : Memory :=
    { rodata := wordsToBytes text
      stack := ByteArray.mk (Array.replicate stackMax 0)
      heap := ByteArray.mk (Array.replicate heap 0)
      input := #[{ vaddrOffset := 0, data := input, addressSpaceReserved := input.size,
                   writable := true }] }
  let s := p.initState cu mem
  let s := { s with reg := Vector.ofFn fun i => UInt64.ofNat (regs.getD i.val 0) }
  let hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
  match verify p with
  | .error _ => pure "vfy"
  | .ok () =>
    match run p noSyscalls s () with
    | .gap g _ _ => throw s!"unmodelled: {g}"
    | .fault _ s' _ => pure s!"fault {hex s'.cu}"
    | .exit s' _ =>
      let regs := (List.range 11).map fun i => hex (s'.reg.toArray.getD i 0).toNat
      let inp := toHex (s'.mem.bytes (.input 0))
      pure s!"ok {hex s'.cu} {" ".intercalate regs} {inp}"

/-- Compare model and oracle on every case.  Returns (cases, mismatches). -/
def runFiles (cases expected : System.FilePath) : IO (Nat × Array String) := do
  let cs := (← IO.FS.lines cases).filter (· ≠ "")
  let es := (← IO.FS.lines expected).filter (· ≠ "")
  if cs.size ≠ es.size then
    return (0, #[s!"{cases}: {cs.size} cases but {es.size} expected results"])
  let mut errs : Array String := #[]
  for i in [0:cs.size] do
    let got := match runCase cs[i]! with | .ok r => r | .error e => s!"harness error: {e}"
    if got ≠ es[i]! then
      errs := errs.push s!"case {i + 1}:\n  input    {cs[i]!}\n  expected {es[i]!}\n  got      {got}"
  return (cs.size, errs)

end Svm.Harness.VmDiff
