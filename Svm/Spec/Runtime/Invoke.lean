import Svm.Spec.Runtime.Borrowed

/-!
# Instruction stack and the invocation interface

Models: Firedancer `fd_instr_stack_push`, `fd_txn_ctx_push`,
`fd_instr_stack_pop` (`src/flamenco/runtime/fd_executor.c`).
Agave: `InvokeContext::push` / `pop` (`program-runtime/src/invoke_context.rs`),
`TransactionContext::push` / `pop` (`transaction-context`).

Every instruction, top-level or invoked by another program, is pushed on the
instruction stack before it runs and popped afterwards.  Pushing enforces
the limits on nesting and on the number of instructions per transaction,
forbids reentrancy other than direct self-recursion, and checks that the
caller has not created or destroyed lamports so far.  Popping checks the
same for the instruction that just ran.
-/

namespace Svm

/-- What executing one instruction produced. -/
structure InstrOutcome where
  txn : TxnCtx
  /-- Compute units left. -/
  cu : Nat
  result : Except InstrError Unit
  /-- The first modelling gap reached, if any; `result` is then not
  meaningful. -/
  unmodelled : Option String := none

/-- Executes an instruction on top of the current instruction stack with
the given compute units.  This is how a program invokes another one: the
cross-program invocation syscalls and the builtin programs that invoke
other builtins receive the executor through this interface. -/
abbrev Invoker := TxnCtx → InstrInfo → Nat → InstrOutcome

namespace TxnCtx

/-- Height of the instruction stack: 1 inside a top-level instruction. -/
def stackHeight (t : TxnCtx) : Nat := t.stack.length

/-- Firedancer `fd_instr_stack_push` and `fd_txn_ctx_push`.  The caller has
already appended the instruction to the trace. -/
def push (t : TxnCtx) (instr : InstrInfo) : Except InstrError TxnCtx := do
  if (t.programKey? instr).isNone then throw .unsupportedProgramId
  -- A program may be invoked again only by itself, directly.
  if let top :: _ := t.stack then
    let contains := t.stack.any (·.instr.programIdx == instr.programIdx)
    let isLast := top.instr.programIdx == instr.programIdx
    if contains && !isLast then throw .reentrancyNotAllowed
  let startLamports := t.instrLamports instr
  if let top :: _ := t.stack then
    if t.instrLamports top.instr ≠ top.startLamports then throw .unbalancedInstruction
  if t.trace.size > maxInstructionTraceLength then throw .maxInstructionTraceLengthExceeded
  if t.stack.length ≥ maxInstructionStackDepth then throw .callDepth
  let t := { t with stack := { instr, startLamports } :: t.stack }
  return t.markCurrentInstr t.currentIdx

/-- Firedancer `fd_instr_stack_pop`: the stack without its top, and whether
the popped instruction left the lamports of its accounts balanced.  The
caller reports the error only if the instruction otherwise succeeded. -/
def pop (t : TxnCtx) : TxnCtx × Except InstrError Unit :=
  match t.stack with
  | [] => (t, .error .callDepth)
  | top :: rest =>
    ({ t with stack := rest },
     if t.instrLamports top.instr ≠ top.startLamports then .error .unbalancedInstruction
     else .ok ())

/-- Start top-level instruction number `index`: record it in the trace. -/
def beginTopLevel (t : TxnCtx) (instr : InstrInfo) (index : Nat) : TxnCtx :=
  { t with trace := t.trace.push { instr, stackHeight := 1 }, currentIdx := index }

end TxnCtx
end Svm
