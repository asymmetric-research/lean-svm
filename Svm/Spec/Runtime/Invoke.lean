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

`prepareInstruction` builds the instruction a program invokes and checks
that it does not ask for more privileges than the caller has.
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

/-- An account of the instruction to invoke, as the caller names it. -/
structure CpiMeta where
  key : Pubkey
  isWritable : Bool
  isSigner : Bool

structure CpiInstr where
  programId : Pubkey
  metas : Array CpiMeta
  data : ByteArray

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
/-! ## Building an invoked instruction -/

/-- The privilege rule of invocations: an account the callee instruction
names must be an account of the caller's instruction; it may be writable
only if it is writable there, and a signer only if it is a signer there or
one of the addresses the caller signs for.  Returns the account's index in
the caller's instruction. -/
def checkPrivileges (t : TxnCtx) (caller : InstrInfo) (signers : Array ByteArray)
    (writable signer : Bool) (idx : Nat) : Except InstrError Nat :=
  match caller.accounts.findIdx? (·.indexInTxn == idx) with
  | none => .error .missingAccount
  | some c =>
    if writable && !TxnCtx.isWritableIdx caller c then .error .privilegeEscalation
    else if signer && !(TxnCtx.isSignerIdx caller c
        || signers.contains ((t.keys[idx]?.map (·.bytes)).getD ByteArray.empty)) then
      .error .privilegeEscalation
    else .ok c

/-- Firedancer `fd_vm_prepare_instruction` (Agave
`prepare_next_instruction`): the callee instruction, with the privileges
of an account being the union over its occurrences.  Fails unless every
account is known to the transaction and passes `checkPrivileges`, and the
program is an account of the caller's instruction. -/
def prepareInstruction (t : TxnCtx) (caller : InstrInfo) (ci : CpiInstr)
    (signers : Array ByteArray) : Except InstrError InstrInfo := do
  let idxs ← ci.metas.toList.mapM fun m =>
    match t.keys.findIdx? (· = m.key) with
    | some i => pure i
    | none => throw .missingAccount
  let flag (sel : CpiMeta → Bool) (idx : Nat) : Bool :=
    (ci.metas.toList.zip idxs).any fun (m, i) => i == idx && sel m
  let some programIdx := t.keys.findIdx? (· = ci.programId) | throw .missingAccount
  let accounts ← idxs.mapM fun idx => do
    let writable := flag (·.isWritable) idx
    let signer := flag (·.isSigner) idx
    let c ← checkPrivileges t caller signers writable signer idx
    pure { indexInTxn := idx, indexInCaller := c, isWritable := writable, isSigner := signer
           : InstrAccount }
  if !caller.accounts.any (·.indexInTxn == programIdx) then throw .missingAccount
  return { programIdx, accounts := accounts.toArray, data := ci.data }

end Svm
