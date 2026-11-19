import Svm.Spec.Sbpf.Decode
import Svm.Spec.Sbpf.Alu
import Svm.Spec.Sbpf.Memory

/-!
# sBPF interpreter: small-step semantics

Models: Firedancer `src/flamenco/vm/fd_vm_interp_core.c` and `fd_vm_init`
(`src/flamenco/vm/fd_vm.c`).
Agave: `anza-xyz/sbpf` `src/interpreter.rs`, `src/vm.rs`.

## Compute units

Every executed instruction costs one compute unit, charged *before* the
instruction runs; a two-word `lddw` costs one.  Firedancer and the Agave JIT
instead bill a whole linear run at the next branch.  The two agree on every
observable (fault or not, units left, effects of a successful run): a run
that overspends always ends in `exceededMaxInstructions` with zero units
left, and its side effects are discarded with the failed instruction.

One known difference, on unverifiable programs only: an `endian` instruction
with an invalid width (rejected by the verifier) halts Firedancer without
billing the current linear run.
-/

namespace Svm

/-- `FD_VM_STACK_FRAME_MAX`. -/
def maxCallDepth : Nat := 64

/-- `FD_VM_STACK_FRAME_SZ`. -/
def stackFrameSize : Nat := 4096

/-- Murmur3 hash of "entrypoint" (`FD_SBPF_ENTRYPOINT_HASH`). -/
def entrypointHash : U32 := 0x71e3cf81

/-- Firedancer: `fd_pchash_inverse` (`src/ballet/murmur3/fd_murmur3.h`).
Recovers the target pc from the `imm` of a pre-v3 internal call. -/
def pchashInverse (h : U32) : U32 :=
  let rotr (x n : U32) : U32 := (x >>> n) ||| (x <<< (32 - n))
  let x := h
  let x := x ^^^ (x >>> 16)
  let x := x * 0x7ed1b41d
  let x := x ^^^ (x >>> 13) ^^^ (x >>> 26)
  let x := x * 0xa5cb9243
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ 8
  let x := x - 0xe6546b64
  let x := x * 0xcccccccd
  let x := rotr x 13
  let x := x - 0xe6546b64
  let x := x * 0xcccccccd
  let x := rotr x 13
  let x := x * 0x56ed309b
  let x := rotr x 15
  x * 0xdee13bb1

/-- The immutable part of a VM instance. -/
structure Program where
  version : SbpfVersion
  /-- Instruction words. -/
  text : Array U64
  entryPc : Nat
  /-- Offset of the text section inside the program region, as seen by
  `callx` (0 for sBPF v3+). -/
  textOff : Nat
  /-- Valid targets of pre-v3 internal calls (from the ELF loader). -/
  isCalldest : Nat → Bool
  /-- Registered syscall keys. -/
  isSyscall : U32 → Bool
  /-- Feature `virtual_address_space_adjustments`. -/
  vasAdjust : Bool
  /-- Every word of `text`, decoded on first use and then kept with the
  program (an execution aid: the semantics read `text`; see `stepFast`).
  Lazy, so that checking a program that is not run costs nothing. -/
  decoded : Thunk (Array (Option Instr)) :=
    Thunk.mk fun _ => text.map fun w => decode version (RawInstr.ofWord w)
  decoded_eq : decoded.get = text.map (fun w => decode version (RawInstr.ofWord w)) := by rfl

namespace Program

/-- Firedancer: `vm->stack_push_frame_count > 1`. -/
def stackGaps (p : Program) : Bool := p.version.stackFrameGaps && !p.vasAdjust

/-- Amount added to r10 on a call
(`vm->stack_frame_sz * vm->stack_push_frame_count`). -/
def stackBump (p : Program) : Nat :=
  if p.stackGaps then 2 * stackFrameSize
  else if p.version.manualStackFrameBump then 0
  else stackFrameSize

def memCfg (p : Program) : MemCfg :=
  { lowerRodata := p.version.lowerRodataVaddr, stackGaps := p.stackGaps,
    vasAdjust := p.vasAdjust }

end Program

/-- Callee-saved state pushed by a call. -/
structure Frame where
  r6 : U64
  r7 : U64
  r8 : U64
  r9 : U64
  r10 : U64
  /-- pc of the call instruction. -/
  pc : Nat

/-- The machine state an instruction acts on.  It deliberately excludes the
compute meter: executing an instruction can neither read nor change it. -/
structure Machine where
  reg : Vector U64 16
  pc : Nat
  /-- Call stack, innermost frame first. -/
  frames : List Frame
  mem : Memory

namespace Machine

@[inline] def getReg (m : Machine) (r : Reg) : U64 := m.reg[r.val]'r.isLt

@[inline] def setReg (m : Machine) (r : Reg) (x : U64) : Machine :=
  { m with reg := m.reg.set r.val x r.isLt }

@[inline] def setPc (m : Machine) (pc : Nat) : Machine := { m with pc }

@[inline] def setMem (m : Machine) (mem : Memory) : Machine := { m with mem }

@[inline] def setFrames (m : Machine) (frames : List Frame) : Machine := { m with frames }

@[inline] def advance (m : Machine) (n : Nat := 1) : Machine := m.setPc (m.pc + n)

end Machine

/-- Machine state plus compute units left. -/
structure VmState extends Machine where
  cu : Nat

/-- Firedancer: register and execution state set up by `fd_vm_init`. -/
def Program.initState (p : Program) (cu : Nat) (mem : Memory) (r2 : U64 := 0) : VmState :=
  let r10 := stackRegionStart +
    UInt64.ofNat (if p.version.manualStackFrameBump then stackMax else stackFrameSize)
  let reg : Vector U64 16 := Vector.replicate 16 0
  let reg := (reg.set 1 inputRegionStart).set 2 r2 |>.set 10 r10
  { reg, pc := p.entryPc, cu, frames := [], mem }

namespace Operand

def isImm : Operand → Bool
  | .imm _ => true
  | .reg _ => false

/-- Operand value with a sign-extended immediate. -/
def sx (o : Operand) (m : Machine) : U64 :=
  match o with
  | .reg r => m.getReg r
  | .imm i => sx32 i

/-- Operand value with a zero-extended immediate. -/
def zx (o : Operand) (m : Machine) : U64 :=
  match o with
  | .reg r => m.getReg r
  | .imm i => zx32 i

end Operand

/-- Result of executing one instruction. -/
inductive ExecResult where
  /-- Execution continues. -/
  | next (m : Machine)
  /-- The instruction is a syscall; `m` is the state after the call
  instruction (pc advanced), on which the handler acts. -/
  | syscall (key : U32) (m : Machine)
  /-- The outermost frame returned. -/
  | exit (m : Machine)
  | fault (f : Fault)

/-- Target of a relative jump, wrapping like the C `ulong` pc. -/
def jumpTarget (pc : Nat) (off : U16) : Nat :=
  (UInt64.ofNat pc + sx16 off + 1).toNat

/-- Firedancer: `FD_VM_INTERP_STACK_PUSH`. -/
def pushFrame (p : Program) (m : Machine) : Except Fault Machine :=
  if m.frames.length + 1 ≥ maxCallDepth then throw .callDepthExceeded
  else
    let f : Frame :=
      { r6 := m.getReg 6, r7 := m.getReg 7, r8 := m.getReg 8, r9 := m.getReg 9,
        r10 := m.getReg 10, pc := m.pc }
    pure ((m.setFrames (f :: m.frames)).setReg 10
      (m.getReg 10 + UInt64.ofNat p.stackBump))

/-- Execute a decoded instruction. -/
def exec (p : Program) (m : Machine) : Instr → ExecResult
  | .alu w op d src =>
    match aluEval p.version w op src.isImm (m.getReg d) (src.sx m) with
    | .ok x => .next ((m.setReg d x).advance)
    | .error f => .fault f
  | .neg w d => .next ((m.setReg d (negEval w (m.getReg d))).advance)
  | .pqr w op d src =>
    match pqrEval w op (m.getReg d) (src.sx m) (src.zx m) with
    | .ok x => .next ((m.setReg d x).advance)
    | .error f => .fault f
  | .hor64 d imm => .next ((m.setReg d (m.getReg d ||| (zx32 imm <<< 32))).advance)
  | .lddw d lo =>
    match p.text[m.pc + 1]? with
    | none => .fault .executionOverrun
    | some w2 =>
      .next ((m.setReg d (zx32 lo ||| (zx32 (RawInstr.ofWord w2).imm <<< 32))).advance 2)
  | .endian big d bits =>
    match endianEval big bits (m.getReg d) with
    | .ok x => .next ((m.setReg d x).advance)
    | .error f => .fault f
  | .load sz d src off =>
    let vaddr := m.getReg src + sx16 off
    match m.mem.translate p.memCfg vaddr sz.bytes false with
    | none => .fault (.accessViolation vaddr sz.bytes false)
    | some l => .next ((m.setReg d (m.mem.load l sz.bytes)).advance)
  | .store sz d off src =>
    let vaddr := m.getReg d + sx16 off
    let mem := m.mem.growForWrite p.memCfg vaddr sz.bytes
    match mem.translate p.memCfg vaddr sz.bytes true with
    | none => .fault (.accessViolation vaddr sz.bytes true)
    | some l => .next ((m.setMem (mem.store l sz.bytes (src.sx m))).advance)
  | .ja off => .next (m.setPc (jumpTarget m.pc off))
  | .jmp w c d src off =>
    let taken :=
      match w with
      | .w64 => c.eval (m.getReg d) (src.sx m)
      | .w32 => c.eval32 (lo32 (m.getReg d)) (lo32 (src.sx m))
    .next (if taken then m.setPc (jumpTarget m.pc off) else m.advance)
  | .call src imm =>
    if p.version.staticSyscalls then
      -- SIMD-0178: `src` selects syscall (0) or relative internal call (1).
      if src.val = 0 then
        if p.isSyscall imm then .syscall imm m.advance else .fault .unsupportedInstruction
      else if src.val = 1 then
        let target : Int := (m.pc : Int) + imm.toInt32.toInt + 1
        if target < 0 ∨ target ≥ (p.text.size : Int) then .fault .unsupportedInstruction
        else
          match pushFrame p m with
          | .ok m' => .next (m'.setPc target.toNat)
          | .error f => .fault f
      else .fault .unsupportedInstruction
    else if p.isSyscall imm then .syscall imm m.advance
    else if imm = entrypointHash then
      match pushFrame p m with
      | .ok m' => .next (m'.setPc p.entryPc)
      | .error f => .fault f
    else
      let target := (pchashInverse imm).toNat
      if target ≥ p.text.size ∨ !p.isCalldest target then .fault .unsupportedInstruction
      else
        match pushFrame p m with
        | .ok m' => .next (m'.setPc target)
        | .error f => .fault f
  | .callx d src imm =>
    -- The frame is pushed before the target is validated, and (except for
    -- the v2 form) before the target register is read.
    match pushFrame p m with
    | .error f => .fault f
    | .ok m' =>
      let vaddr :=
        if p.version.callxUsesSrcReg then m.getReg src
        else if p.version.callxUsesDstReg then m'.getReg d
        else m'.getReg ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩
      let region := (vaddr >>> 32).toNat
      let target := ((vaddr &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat / 8
      if region ≠ 1 ∨ target ≥ p.text.size then .fault .callOutsideTextSegment
      else .next (m'.setPc target)
  | .exit =>
    match m.frames with
    | [] => .exit m
    | f :: rest =>
      let m := (((((m.setReg 6 f.r6).setReg 7 f.r7).setReg 8 f.r8).setReg 9 f.r9).setReg 10 f.r10)
      .next ((m.setFrames rest).setPc (f.pc + 1))

/-- The decoded instruction at `pc`, if the word exists and is a valid
opcode for the program's version. -/
def Program.instrAt (p : Program) (pc : Nat) : Option Instr :=
  p.text[pc]?.bind fun w => decode p.version (RawInstr.ofWord w)

inductive StepResult where
  | next (s : VmState)
  | syscall (key : U32) (s : VmState)
  | exit (s : VmState)
  /-- The state is the one before the faulting instruction, with the
  compute units left after the fault. -/
  | fault (f : Fault) (s : VmState)

/-- Attach the compute units left to the result of executing an
instruction on machine state `m`. -/
def ExecResult.withCu (m : Machine) : ExecResult → Nat → StepResult
  | .next m', cu => .next { m' with cu }
  | .syscall key m', cu => .syscall key { m' with cu }
  | .exit m', cu => .exit { m' with cu }
  | .fault f, cu => .fault f { m with cu }

/-- One interpreter step: charge a compute unit, fetch, decode, execute. -/
def step (p : Program) (s : VmState) : StepResult :=
  match s.cu with
  | 0 => .fault .exceededMaxInstructions s
  | cu + 1 =>
    match p.text[s.pc]? with
    | none => .fault .executionOverrun { s with cu }
    | some w =>
      match decode p.version (RawInstr.ofWord w) with
      | none => .fault .unsupportedInstruction { s with cu }
      | some i => (exec p s.toMachine i).withCu s.toMachine cu

/-! ## Compiled form

`step` keeps the state before the instruction for the fault case, so as
`exec` runs the machine has two owners, and every register or memory write
copies the register vector or a whole memory buffer.  `step` is compiled
as `stepFast`, which avoids both:

* a store can only fault before it writes; `stepFast` checks that first and
  then gives up the old state, so that the buffer is written in place;
* other instructions run through `execFast`, which is `exec` except that a
  fault hands back the machine it was given (`execFast_eq`), so the caller
  need not keep its own reference;
* the instruction is fetched from `Program.decoded`, decoded once per
  program, not decoded from `text` at every step (`decoded_getElem?`). -/

theorem Program.decoded_getElem? (p : Program) (pc : Nat) :
    p.decoded.get[pc]? = p.text[pc]?.map fun w => decode p.version (RawInstr.ofWord w) := by
  rw [p.decoded_eq, Array.getElem?_map]

/-- `ExecResult` with the machine to report on a fault. -/
inductive ExecResultF where
  | next (m : Machine)
  | syscall (key : U32) (m : Machine)
  | exit (m : Machine)
  | fault (f : Fault) (m : Machine)

/-- An `ExecResult` with `m` as the machine of a fault. -/
def ExecResult.keep (m : Machine) : ExecResult → ExecResultF
  | .next m' => .next m'
  | .syscall key m' => .syscall key m'
  | .exit m' => .exit m'
  | .fault f => .fault f m

/-- `ExecResultF.withCu` is `ExecResult.withCu` (`withCu_keep`). -/
def ExecResultF.withCu : ExecResultF → Nat → StepResult
  | .next m, cu => .next { m with cu }
  | .syscall key m, cu => .syscall key { m with cu }
  | .exit m, cu => .exit { m with cu }
  | .fault f m, cu => .fault f { m with cu }

theorem withCu_keep (r : ExecResult) (m : Machine) (cu : Nat) :
    (r.keep m).withCu cu = r.withCu m cu := by
  cases r <;> rfl

/-- `exec`, with a fault reporting the input machine (`execFast_eq`).
Every fault arm returns `m` before anything is written to it, so `m` is
used once on every path. -/
def execFast (p : Program) (m : Machine) : Instr → ExecResultF
  | .alu w op d src =>
    match aluEval p.version w op src.isImm (m.getReg d) (src.sx m) with
    | .ok x => .next ((m.setReg d x).advance)
    | .error f => .fault f m
  | .neg w d => .next ((m.setReg d (negEval w (m.getReg d))).advance)
  | .pqr w op d src =>
    match pqrEval w op (m.getReg d) (src.sx m) (src.zx m) with
    | .ok x => .next ((m.setReg d x).advance)
    | .error f => .fault f m
  | .hor64 d imm => .next ((m.setReg d (m.getReg d ||| (zx32 imm <<< 32))).advance)
  | .lddw d lo =>
    match p.text[m.pc + 1]? with
    | none => .fault .executionOverrun m
    | some w2 =>
      .next ((m.setReg d (zx32 lo ||| (zx32 (RawInstr.ofWord w2).imm <<< 32))).advance 2)
  | .endian big d bits =>
    match endianEval big bits (m.getReg d) with
    | .ok x => .next ((m.setReg d x).advance)
    | .error f => .fault f m
  | .load sz d src off =>
    let vaddr := m.getReg src + sx16 off
    match m.mem.translate p.memCfg vaddr sz.bytes false with
    | none => .fault (.accessViolation vaddr sz.bytes false) m
    | some l => .next ((m.setReg d (m.mem.load l sz.bytes)).advance)
  | .store sz d off src =>
    let vaddr := m.getReg d + sx16 off
    let mem := m.mem.growForWrite p.memCfg vaddr sz.bytes
    match mem.translate p.memCfg vaddr sz.bytes true with
    | none => .fault (.accessViolation vaddr sz.bytes true) m
    | some l => .next ((m.setMem (mem.store l sz.bytes (src.sx m))).advance)
  | .ja off => .next (m.setPc (jumpTarget m.pc off))
  | .jmp w c d src off =>
    let taken :=
      match w with
      | .w64 => c.eval (m.getReg d) (src.sx m)
      | .w32 => c.eval32 (lo32 (m.getReg d)) (lo32 (src.sx m))
    .next (if taken then m.setPc (jumpTarget m.pc off) else m.advance)
  | .call src imm =>
    if p.version.staticSyscalls then
      if src.val = 0 then
        if p.isSyscall imm then .syscall imm m.advance else .fault .unsupportedInstruction m
      else if src.val = 1 then
        let target : Int := (m.pc : Int) + imm.toInt32.toInt + 1
        if target < 0 ∨ target ≥ (p.text.size : Int) then .fault .unsupportedInstruction m
        else
          match pushFrame p m with
          | .ok m' => .next (m'.setPc target.toNat)
          | .error f => .fault f m
      else .fault .unsupportedInstruction m
    else if p.isSyscall imm then .syscall imm m.advance
    else if imm = entrypointHash then
      match pushFrame p m with
      | .ok m' => .next (m'.setPc p.entryPc)
      | .error f => .fault f m
    else
      let target := (pchashInverse imm).toNat
      if target ≥ p.text.size ∨ !p.isCalldest target then .fault .unsupportedInstruction m
      else
        match pushFrame p m with
        | .ok m' => .next (m'.setPc target)
        | .error f => .fault f m
  | .callx d src imm =>
    match pushFrame p m with
    | .error f => .fault f m
    | .ok m' =>
      let vaddr :=
        if p.version.callxUsesSrcReg then m.getReg src
        else if p.version.callxUsesDstReg then m'.getReg d
        else m'.getReg ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩
      let region := (vaddr >>> 32).toNat
      let target := ((vaddr &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat / 8
      if region ≠ 1 ∨ target ≥ p.text.size then .fault .callOutsideTextSegment m
      else .next (m'.setPc target)
  | .exit =>
    match m.frames with
    | [] => .exit m
    | f :: rest =>
      let m := (((((m.setReg 6 f.r6).setReg 7 f.r7).setReg 8 f.r8).setReg 9 f.r9).setReg 10 f.r10)
      .next ((m.setFrames rest).setPc (f.pc + 1))

theorem execFast_eq (p : Program) (m : Machine) (i : Instr) :
    execFast p m i = (exec p m i).keep m := by
  cases i <;> simp only [execFast, exec] <;> (repeat' split) <;> rfl

def stepFast (p : Program) (s : VmState) : StepResult :=
  match s.cu with
  | 0 => .fault .exceededMaxInstructions s
  | cu + 1 =>
    match p.decoded.get[s.pc]? with
    | none => .fault .executionOverrun { s with cu }
    | some di =>
      match di with
      | none => .fault .unsupportedInstruction { s with cu }
      | some (.store sz d off src) =>
        let vaddr := s.getReg d + sx16 off
        let v := src.sx s.toMachine
        let mem := s.mem.growForWrite p.memCfg vaddr sz.bytes
        match mem.translate p.memCfg vaddr sz.bytes true with
        | none => .fault (.accessViolation vaddr sz.bytes true) { s with cu }
        | some l =>
          let pc := s.pc + 1
          -- Give up the state's reference to the memory before writing.
          let s : VmState := { s with mem := Memory.empty, cu }
          .next { s with mem := mem.store l sz.bytes v, pc }
      | some i => (execFast p s.toMachine i).withCu cu

@[csimp] theorem step_eq_stepFast : @step = @stepFast := by
  funext p s
  unfold step stepFast
  cases s.cu with
  | zero => rfl
  | succ cu =>
    simp only [Program.decoded_getElem?]
    cases p.text[s.pc]? with
    | none => rfl
    | some w =>
      simp only [Option.map_some]
      cases decode p.version (RawInstr.ofWord w) with
      | none => rfl
      | some i =>
        cases i <;> first | (simp only [execFast_eq, withCu_keep]; done) | skip
        simp only [exec]
        split <;> simp_all [ExecResult.withCu, Machine.setMem, Machine.advance, Machine.setPc]

/-- Result of a syscall: the new VM state and environment, or a fault with
the state reached when it occurred (effects before the failure persist). -/
inductive SyscallResult (σ : Type) where
  | ok (s : VmState) (env : σ)
  | error (f : Fault) (s : VmState) (env : σ)

/-- A syscall implementation, keyed by the `imm` of the call.  It acts on
the state after the call instruction and on an environment `σ` (the
instruction context; `Unit` for a bare VM).  It may lower `cu` but not
raise it. -/
abbrev SyscallHandler (σ : Type) := U32 → VmState → σ → SyscallResult σ

inductive Outcome (σ : Type) where
  | exit (s : VmState) (env : σ)
  | fault (f : Fault) (s : VmState) (env : σ)

/-- Run for at most `fuel` steps.  `run` supplies enough fuel that the
out-of-fuel branch is unreachable. -/
def runFuel {σ : Type} (p : Program) (h : SyscallHandler σ) : Nat → VmState → σ → Outcome σ
  | 0, s, env => .fault .exceededMaxInstructions { s with cu := 0 } env
  | fuel + 1, s, env =>
    match step p s with
    | .next s' => runFuel p h fuel s' env
    | .exit s' => .exit s' env
    | .fault f s' => .fault f s' env
    | .syscall key s' =>
      match h key s' env with
      -- Firedancer: `cu = fd_ulong_min( cu_req, cu )`.
      | .ok s'' env' => runFuel p h fuel { s'' with cu := min s''.cu s'.cu } env'
      | .error f s'' env' => .fault f { s'' with cu := min s''.cu s'.cu } env'

/-- `runFuel` as compiled (`runFuel_eq_runFuelFast`).  `runFuel` reads
`s'.cu` after the syscall handler returns, so the state before the syscall
stays alive during the handler and every buffer the handler writes is
copied; here the units are read first and the state is handed over (the
handler's writes then go in place, see `Sys.writeBytesFast`). -/
def runFuelFast {σ : Type} (p : Program) (h : SyscallHandler σ) : Nat → VmState → σ → Outcome σ
  | 0, s, env => .fault .exceededMaxInstructions { s with cu := 0 } env
  | fuel + 1, s, env =>
    match step p s with
    | .next s' => runFuelFast p h fuel s' env
    | .exit s' => .exit s' env
    | .fault f s' => .fault f s' env
    | .syscall key s' =>
      let cu := s'.cu
      match h key s' env with
      | .ok s'' env' => runFuelFast p h fuel { s'' with cu := min s''.cu cu } env'
      | .error f s'' env' => .fault f { s'' with cu := min s''.cu cu } env'

@[csimp] theorem runFuel_eq_runFuelFast : @runFuel = @runFuelFast := by
  funext σ p h fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext s env
    simp only [runFuel, runFuelFast, ih]

/-- Run to completion.  Every step consumes a compute unit, so `cu + 1`
steps suffice. -/
def run {σ : Type} (p : Program) (h : SyscallHandler σ) (s : VmState) (env : σ) : Outcome σ :=
  runFuel p h (s.cu + 1) s env

/-- A handler for programs that make no syscalls. -/
def noSyscalls : SyscallHandler Unit := fun _ s env => .error (.syscallError .syscall) s env

end Svm
