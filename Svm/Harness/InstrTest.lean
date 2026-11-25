import Svm.Exec
import Svm.Spec

/-!
# Firedancer instruction test vectors

Runs the text fixtures in Firedancer `src/flamenco/vm/instr_test/` against
the model.  Parser and VM setup follow `src/flamenco/vm/test_vm_instr.c`
token for token, including its quirks:

* a keyword matches when the word is a *prefix* of it (`strncmp` with the
  word length), tried in a fixed order;
* inputs (opcode, registers, input buffer, ...) persist from one fixture to
  the next unless overwritten;
* a fixture is emitted when the next `$` (or end of file) is seen, with the
  input state as of that moment.
-/

namespace Svm.Harness.InstrTest

inductive Status where
  | gap (reason : Gap)
  | ok | fault | verifyFail
  deriving DecidableEq, Repr

def regCnt : Nat := 12

structure Input where
  input : ByteArray := ByteArray.empty
  op : Nat := 0
  dst : Nat := 0
  src : Nat := 0
  off : Nat := 0
  imm : Nat := 0
  reg : Array Nat := Array.replicate regCnt 0
  boundaries : Array Nat := #[]

structure Effects where
  status : Status := .ok
  reg : Array Nat := Array.replicate regCnt 0

structure Fixture where
  line : Nat
  input : Input
  effects : Effects

structure Parser where
  data : ByteArray
  pos : Nat := 0
  line : Nat := 1
  testLine : Nat := 1
  inAssert : Bool := false
  input : Input := {}
  effects : Effects := {}

namespace Parser

def atEnd (p : Parser) : Bool := p.pos ≥ p.data.size

def peek (p : Parser) : UInt8 := p.data.get! p.pos

def advance (p : Parser) : Parser :=
  { p with pos := p.pos + 1, line := if p.peek == 10 then p.line + 1 else p.line }

def isSpace (c : UInt8) : Bool := c == 32 || (9 ≤ c && c ≤ 13)
def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def isAlpha (c : UInt8) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

def hexVal? (c : UInt8) : Option Nat :=
  if isDigit c then some (c.toNat - 48)
  else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c && c ≤ 70 then some (c.toNat - 55)
  else none

partial def skipSpace (p : Parser) : Parser :=
  if !p.atEnd && isSpace p.peek then skipSpace p.advance else p

def assignSep (p : Parser) : Except String Parser := do
  let p := p.skipSpace
  if p.atEnd || p.peek != 61 then throw s!"expected '=' at line {p.line}"
  pure p.advance.skipSpace

partial def hexInt (p : Parser) : Except String (Parser × Nat) :=
  let rec go (p : Parser) (acc : Nat) (empty : Bool) : Parser × Nat × Bool :=
    if p.atEnd then (p, acc, empty)
    else match hexVal? p.peek with
      | some d => go p.advance ((acc * 16 + d) % 2 ^ 64) false
      | none => (p, acc, empty)
  let (p', v, empty) := go p 0 true
  if empty then .error s!"expected hex integer at line {p.line}" else .ok (p', v)

partial def hexBuf (p : Parser) : Parser × ByteArray :=
  let rec go (p : Parser) (acc : ByteArray) : Parser × ByteArray :=
    if p.pos + 1 < p.data.size then
      match hexVal? p.peek, hexVal? (p.data.get! (p.pos + 1)) with
      | some hi, some lo => go p.advance.advance (acc.push (UInt8.ofNat (hi * 16 + lo)))
      | _, _ => (p, acc)
    else (p, acc)
  go p ByteArray.empty

partial def word (p : Parser) : Parser × String :=
  let rec go (p : Parser) (acc : String) : Parser × String :=
    if p.atEnd then (p, acc)
    else
      let c := p.peek
      if isAlpha c || isDigit c || c == 95 then go p.advance (acc.push (Char.ofNat c.toNat))
      else (p, acc)
  go p ""

partial def skipLine (p : Parser) : Parser :=
  if p.atEnd then p
  else if p.peek == 10 then p.advance else skipLine p.advance

def emit (p : Parser) (line : Nat) : Fixture :=
  { line, input := p.input, effects := p.effects }

/-- `parse_token`: consume one token; returns a fixture when one is ready. -/
def token (p : Parser) : Except String (Parser × Option Fixture) := do
  let p := p.skipSpace
  if p.atEnd then
    if p.inAssert then
      return ({ p with inAssert := false }, some (p.emit p.testLine))
    else return (p, none)
  let c := p.peek
  if c == 36 then -- '$'
    let fx := if p.inAssert then some (p.emit p.testLine) else none
    return ({ p.advance with inAssert := false, testLine := p.line }, fx)
  if c == 35 then -- '#'
    return (p.skipLine, none)
  if c == 58 then -- ':'
    return ({ p.advance with inAssert := true,
                             effects := { p.effects with reg := p.input.reg } }, none)
  let (p, w) := p.word
  let is (kw : String) : Bool := w.isPrefixOf kw
  if is "input" then
    let p ← p.assignSep
    let (p, buf) := p.hexBuf
    return ({ p with input := { p.input with input := buf, boundaries := #[] } }, none)
  else if is "region_boundary" then
    let (p, v) ← (← p.assignSep).hexInt
    return ({ p with input := { p.input with boundaries := p.input.boundaries.push (v % 2 ^ 32) } }, none)
  else if is "op" then
    let (p, v) ← (← p.assignSep).hexInt
    if v > 255 then throw s!"opcode out of range at line {p.line}"
    return ({ p with input := { p.input with op := v } }, none)
  else if is "dst" then
    let (p, v) ← (← p.assignSep).hexInt
    return ({ p with input := { p.input with dst := v % 16 } }, none)
  else if is "src" then
    let (p, v) ← (← p.assignSep).hexInt
    return ({ p with input := { p.input with src := v % 16 } }, none)
  else if is "off" then
    let (p, v) ← (← p.assignSep).hexInt
    if v > 0xffff then throw s!"offset out of range at line {p.line}"
    return ({ p with input := { p.input with off := v } }, none)
  else if is "imm" then
    let (p, v) ← (← p.assignSep).hexInt
    return ({ p with input := { p.input with imm := v } }, none)
  else if is "ok" then
    return ({ p with effects := { p.effects with status := .ok } }, none)
  else if is "err" then
    return ({ p with effects := { p.effects with status := .fault } }, none)
  else if is "vfy" || is "vfyub" then
    return ({ p with effects := { p.effects with status := .verifyFail } }, none)
  else if w.length ≥ 2 && w.front == 'r' && ((w.toList.getD 1 ' ').isDigit) then
    let some r := (w.drop 1).toNat? | throw s!"bad register '{w}' at line {p.line}"
    if r ≥ regCnt then throw s!"register out of range at line {p.line}"
    let (p, v) ← (← p.assignSep).hexInt
    if p.inAssert then
      return ({ p with effects := { p.effects with reg := p.effects.reg.set! r v } }, none)
    else
      return ({ p with input := { p.input with reg := p.input.reg.set! r v } }, none)
  else
    throw s!"unexpected token '{w}' at line {p.line}"

partial def all (p : Parser) (acc : Array Fixture) : Except String (Array Fixture) := do
  let wasEnd := p.atEnd
  let (p, fx) ← p.token
  let acc := match fx with | some f => acc.push f | none => acc
  if wasEnd || (p.atEnd && !p.inAssert) then pure acc else all p acc

end Parser

def parse (data : ByteArray) : Except String (Array Fixture) :=
  Parser.all { data } #[]

/-- Little-endian bytes of the instruction words (the test maps the text as
rodata). -/
def wordsToBytes (ws : Array U64) : ByteArray :=
  ws.foldl (fun acc w => storeLE (acc ++ ByteArray.mk (Array.replicate 8 0)) acc.size w.toNat 8)
    ByteArray.empty

/-- `run_input`: assemble `[instr, (lddw tail), exit]` and set up the VM. -/
def setup (v : SbpfVersion) (inp : Input) : Program × VmState :=
  let instr : RawInstr :=
    { opc := UInt8.ofNat inp.op
      dst := ⟨inp.dst % 16, Nat.mod_lt _ (by decide)⟩
      src := ⟨inp.src % 16, Nat.mod_lt _ (by decide)⟩
      off := UInt16.ofNat inp.off
      imm := UInt32.ofNat inp.imm }
  let text : Array U64 := #[instr.toWord]
  let text := if inp.op = 0x18 then text.push (UInt64.ofNat ((inp.imm / 2 ^ 32) % 2 ^ 32 * 2 ^ 32)) else text
  let text := text.push 0x95
  let regions : Array InputRegion :=
    if inp.boundaries.isEmpty then
      #[{ vaddrOffset := 0, data := inp.input, addressSpaceReserved := inp.input.size,
          writable := true }]
    else
      (inp.boundaries.foldl (init := ((#[] : Array InputRegion), 0)) fun (acc, cur) b =>
        let sz := (b + 2 ^ 32 - cur) % 2 ^ 32
        (acc.push { vaddrOffset := cur, data := inp.input.extract cur (cur + sz),
                    addressSpaceReserved := sz, writable := true }, cur + sz)).1
  let p : Program :=
    { version := v, text, entryPc := 0, textOff := 0
      isCalldest := fun _ => false, isSyscall := fun _ => false, vasAdjust := false }
  let mem : Memory :=
    { rodata := wordsToBytes text
      stack := ByteArray.mk (Array.replicate stackMax 0)
      heap := ByteArray.empty
      input := regions }
  let s := p.initState 100 mem
  let reg : Vector U64 16 :=
    Vector.ofFn fun i => UInt64.ofNat (inp.reg.getD i.val 0)
  (p, { s with reg })

def runInput (v : SbpfVersion) (inp : Input) : Effects :=
  let (p, s) := setup v inp
  match verify p with
  | .error _ => { status := .verifyFail }
  | .ok () =>
    match run p noSyscalls s () with
    | .gap g _ _ => { status := .gap g }
    | .fault _ _ _ => { status := .fault }
    | .exit s' _ =>
      { status := .ok, reg := (Array.range regCnt).map fun i => (s'.reg.toArray.getD i 0).toNat }

/-- Returns the mismatch descriptions for one fixture (empty = pass). -/
def check (v : SbpfVersion) (f : Fixture) : Array String := Id.run do
  let actual := runInput v f.input
  let mut errs : Array String := #[]
  if actual.status ≠ f.effects.status then
    errs := errs.push s!"line {f.line}: expected status {repr f.effects.status}, got {repr actual.status}"
  if actual.status = .ok ∧ f.effects.status = .ok then
    for i in [0:regCnt] do
      let e := f.effects.reg.getD i 0
      let a := actual.reg.getD i 0
      if e ≠ a then
        errs := errs.push s!"line {f.line}: expected r{i} = {String.ofList (Nat.toDigits 16 e)}, got {String.ofList (Nat.toDigits 16 a)}"
  return errs

/-- Run one fixture file.  Returns (fixtures run, failure messages). -/
def runFile (v : SbpfVersion) (path : System.FilePath) : IO (Nat × Array String) := do
  let data ← IO.FS.readBinFile path
  match parse data with
  | .error e => pure (0, #[s!"{path}: parse error: {e}"])
  | .ok fixtures =>
    let errs := fixtures.foldl (fun acc f => acc ++ (check v f).map (s!"{path}: " ++ ·)) #[]
    pure (fixtures.size, errs)

/-- The file lists of `test_vm_instr.c`'s default run. -/
def suites : List (SbpfVersion × String × List String) :=
  [ (.v0, "v0", ["opcode", "bitwise", "int_math", "jump", "load", "shift"]),
    (.v2, "v2", ["opcode", "bitwise", "int_math", "jump", "load", "shift"]),
    (.v3, "v3", ["jump"]) ]

end Svm.Harness.InstrTest
