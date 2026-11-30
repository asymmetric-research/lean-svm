import Svm.Exec.Specialize
import Svm.Exec.CompileForExec
import Svm.Exec.ProgramCache
import Svm.Exec.Serialize
import Svm.Exec.Syscalls
import Svm.Exec.ZkMultiscalar
import Svm.Spec.Txn.Execute

/-! Executable replay specializes the actual specification bodies. Only the
recursive loops need induction; the straight-line callers reduce back to the
specification once the equivalence of the supplied operation is known. -/

namespace Svm.Exec

compile_for_exec Precompile.ed25519 as ed25519Precompile
compile_for_exec Precompile.execute as precompile

-- Do not export private sparse eliminators when Lean realizes equation
-- lemmas for imported matchers. Proof modules realize those lemmas too.
set_option backward.match.sparseCases false

private abbrev Runner := {σ : Type} → Program → SyscallHandler σ → VmState → σ → Outcome σ

/-- Abstract only the VM call from the BPF execution rule. -/
private def bpfBody : Runner → type_of% bpfExecute :=
  (show { body : Runner → type_of% bpfExecute // body (@run) = bpfExecute } from
    ⟨_, by delta bpfExecute; generalize @run = runner; rfl⟩).val

private def runImage (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo)
    (cu : Nat) (image : Image) (deprecated : Bool) :
    Refinement (bpfExecute invoke env t instr cu image.ready deprecated) :=
  ⟨bpfBody (fun _ h s ctx => runPreparedFuel image.ready.program image.decoded h (s.cu+1) s ctx)
      invoke env t instr cu image.ready deprecated, by
    have hr : (fun {σ : Type} (_ : Program) (h : SyscallHandler σ) s ctx =>
        runPreparedFuel image.ready.program image.decoded h (s.cu+1) s ctx) =
        (fun {σ : Type} (_ : Program) (h : SyscallHandler σ) s ctx => run image.ready.program h s ctx) := by
      funext σ p h s ctx
      exact (congrFun (congrFun (runPreparedFuel_eq _ _ h _) s) ctx).symm
    rw [hr]
    rfl⟩

def cachedImage (c : ProgramCache) (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo)
    (cu : Nat) (a : Account) (deprecated : Bool) : InstrOutcome :=
  match c.lookup env.features a with
  | none => { txn := t, cu, result := .error .unsupportedProgramId }
  | some image => (runImage invoke env t instr cu image deprecated).val

theorem cachedImage_eq (c : ProgramCache) : cachedImage c = Svm.executeImage := by
  funext invoke env t instr cu a dep
  unfold cachedImage executeImage
  rw [← c.lookup_eq]
  cases c.lookup env.features a with
  | none => rfl
  | some image => exact (runImage ..).property

private def loader (c : ProgramCache) : Refinement Svm.bpfLoaderExecute :=
  ⟨_, by delta Svm.bpfLoaderExecute; rw [← cachedImage_eq c]⟩

private def dispatch (c : ProgramCache) : Refinement Svm.dispatch :=
  ⟨_, by delta Svm.dispatch; rw [← (loader c).property]⟩

/-- Reuse the push/dispatch/pop rule at each remaining stack depth. -/
private def instrN (c : ProgramCache) : (n : Nat) → Refinement (Svm.executeInstrN n)
  | 0 => ⟨Svm.executeInstrN 0, rfl⟩
  | n + 1 => ⟨_, by
    funext env t i cu
    rw [Svm.executeInstrN, ← (dispatch c).property, ← (instrN c n).property]⟩

private theorem instrN_eq (c : ProgramCache) : (fun n => (instrN c n).val) = Svm.executeInstrN :=
  funext fun n => (instrN c n).property

private def instr (c : ProgramCache) : Refinement Svm.executeInstr :=
  ⟨_, by delta Svm.executeInstr; rw [← instrN_eq c]⟩

private def topLevel (c : ProgramCache) : Refinement Svm.executeTopLevel :=
  ⟨_, by delta Svm.executeTopLevel; rw [← (instr c).property]⟩

private def instructions (cache : ProgramCache) (env : ExecEnv) (tx : Txn) (writable : Array Bool)
    (t : TxnCtx) (cu : Nat) : (i : Nat) → (fuel : Nat) → InstructionRun
  | _, 0 => ⟨t, cu, .ok ()⟩
  | i, fuel + 1 =>
    match tx.instrs[i]? with
    | none => ⟨t, cu, .ok ()⟩
    | some ix =>
      let o := (topLevel cache).val env t (tx.instrInfo writable ix) cu i
      match o.result with
      | .gap g => ⟨o.txn, o.cu, .gap g⟩
      | .error e => ⟨o.txn, o.cu, .error (i, e)⟩
      | .ok () => instructions cache env tx writable o.txn o.cu (i + 1) fuel

private theorem instructions_eq (c : ProgramCache) : instructions c = Svm.runInstructions := by
  funext env tx w t cu i fuel
  induction fuel generalizing i t cu with
  | zero => rfl
  | succ fuel ih =>
    rw [instructions, Svm.runInstructions, (topLevel c).property]
    cases tx.instrs[i]? with
    | none => rfl
    | some ix =>
      dsimp only
      generalize Svm.executeTopLevel env t (tx.instrInfo w ix) cu i = o
      cases o.result <;> first | rfl | apply ih

private def admitted (c : ProgramCache) : Refinement Svm.executeAdmitted :=
  ⟨_, by delta Svm.executeAdmitted; rw [← instructions_eq c]⟩

private def txn (c : ProgramCache) : Refinement Svm.executeTxn :=
  ⟨_, by delta Svm.executeTxn; rw [← (admitted c).property]⟩

def executeTxn (c : ProgramCache) := (txn c).val

theorem executeTxn_eq (c : ProgramCache) : executeTxn c = Svm.executeTxn := (txn c).property

def txnFast (bank : Bank) := executeTxn ⟨bank.features, {}⟩ bank

@[csimp] theorem txnFast_eq : Svm.executeTxn = txnFast := by
  funext bank
  simp only [txnFast, executeTxn_eq]

def topLevelFast (env : ExecEnv) := (topLevel ⟨env.features, {}⟩).val env

@[csimp] theorem topLevelFast_eq : Svm.executeTopLevel = topLevelFast := by
  funext env
  simp only [topLevelFast, (topLevel _).property]

def instrFast (env : ExecEnv) := (instr ⟨env.features, {}⟩).val env

@[csimp] theorem instrFast_eq : Svm.executeInstr = instrFast := by
  funext env
  simp only [instrFast, (instr _).property]

end Svm.Exec
