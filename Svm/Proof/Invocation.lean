import Svm.Proof.AccountRefs
import Svm.Proof.Bpf

/-! Promote a BPF proof through the real instruction dispatcher, stack push
and balance-checked pop. Program selection uses the specified loader. -/
namespace Svm

/-- Resolve the executable selected by a BPF instruction. The boolean selects
the deprecated serialization ABI. Builtins and the loader's own management
instructions have separate dispatch paths. -/
def ExecEnv.bpfTarget? (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) : Option (ReadyProgram × Bool) :=
  match t.programKey? instr, t.accounts[instr.programIdx]? with
  | some key, some prog =>
    match precompiles.contains key, bpfLoaders.contains prog.owner with
    | false, true =>
      (env.bpfImage? t prog).bind fun image =>
        (readyProgram env.features image).map fun rp => (rp, decide (prog.owner = Pubkey.bpfLoaderDeprecated))
    | _, _ => none
  | _, _ => none

theorem dispatch_bpf {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {rp : ReadyProgram} {deprecated : Bool}
    (target : env.bpfTarget? t instr = some (rp, deprecated)) (invoke : Invoker) (cu : Nat) :
    dispatch invoke env t instr cu = bpfExecute invoke env {t with returnData := {}} instr cu rp deprecated := by
  unfold ExecEnv.bpfTarget? at target
  split at target
  · rename_i k prog key slot
    split at target
    · rename_i pre loader
      obtain ⟨image, img, selected⟩ := Option.bind_eq_some_iff.mp target
      obtain ⟨program, load, pair⟩ := Option.map_eq_some_iff.mp selected
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      have bpf : prog.owner ≠ Pubkey.nativeLoader := by
        intro same
        rw [same, show bpfLoaders.contains Pubkey.nativeLoader = false by decide] at loader
        contradiction
      let t' := {t with returnData := ({} : ReturnData)}
      have key' : t'.programKey? instr = some k := key
      have image' : env.bpfImage? t' prog = some image := img
      simp only [dispatch, key, slot, pre, Bool.false_eq_true, ite_false, bpf, loader, Bool.true_or, ite_true]
      change bpfLoaderExecute invoke env t' instr cu = _
      simp [bpfLoaderExecute, executeImage, key', show t'.accounts[instr.programIdx]? = some prog from slot, bpf, image', load] <;> rfl
    · contradiction
  · contradiction

namespace TxnCtx

/-- The state handed to dispatch after a successful push at top level.
The instructions sysvar, when present, has already been marked. -/
def topLevelContext (t : TxnCtx) (instr : InstrInfo) (index : Nat) : TxnCtx :=
  ({t.beginTopLevel instr index with stack := [⟨instr, t.instrLamports instr⟩]}).markCurrentInstr index

theorem push_topLevel {t : TxnCtx} (instr : InstrInfo) (index : Nat) {key : Pubkey}
    (empty : t.stack = []) (program : t.programKey? instr = some key) (room : t.trace.size < maxInstructionTraceLength) :
    (t.beginTopLevel instr index).push instr = .ok (t.topLevelContext instr index) := by
  have p : (t.beginTopLevel instr index).programKey? instr = some key := program
  have depth : (t.beginTopLevel instr index).stack = [] := empty
  have traceSize : ¬ (t.beginTopLevel instr index).trace.size > maxInstructionTraceLength := by
    simp only [beginTopLevel, Array.size_push]; omega
  simp [push, p, depth, traceSize, maxInstructionStackDepth, topLevelContext] <;> rfl

/-- Lamport totals depend on slot lookups. The runtime performs its usual
deduplication for any alias pattern. -/
theorem instrLamports_congr {t t' : TxnCtx}
    (same : ∀ i : Nat, (t'.accounts[i]?.map Account.lamports).getD 0 = (t.accounts[i]?.map Account.lamports).getD 0)
    (instr : InstrInfo) : t'.instrLamports instr = t.instrLamports instr := by
  simp only [instrLamports, same]

/-- A context without the instructions sysvar has an unchanged account table
on a top-level push. -/
theorem markCurrentInstr_absent (t : TxnCtx) (idx : Nat) (absent : Pubkey.sysvarInstructions ∉ t.keys) :
    t.markCurrentInstr idx = t := by
  have found : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none := by
    simp
    exact fun _ member same => absent (same ▸ member)
  simp [markCurrentInstr, found]

/-- Marking the instructions sysvar changes only account data. In particular,
the stack used by the balance check survives a sysvar write. -/
theorem markCurrentInstr_context (t : TxnCtx) (index : Nat) :
    t.markCurrentInstr index = {t with accounts := (t.markCurrentInstr index).accounts} := by
  unfold markCurrentInstr
  repeat' first | rfl | split

theorem markCurrentInstr_other (t : TxnCtx) (index i : Nat) (other : t.keys[i]? ≠ some Pubkey.sysvarInstructions) :
    (t.markCurrentInstr index).accounts[i]? = t.accounts[i]? := by
  unfold markCurrentInstr
  split <;> try rfl
  rename_i j found
  have apart : j ≠ i := by
    intro eq
    subst i
    obtain ⟨bound, key, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    exact other (by simp [bound, of_decide_eq_true key])
  split <;> try rfl
  rename_i a slot
  split <;> try rfl
  exact (t.accounts_setAccount slot _ i).trans (ite_eq_right apart)

/-- Transport an account observation through the instructions sysvar update.
The observer only has to tolerate the two-byte store at the end of the data. -/
theorem markCurrentInstr_observe (t : TxnCtx) (index : Nat) (observe : Account → α)
    (keep : ∀ a : Account, 2 ≤ a.data.size →
      observe {a with data := storeLE a.data (a.data.size-2) (index%65536) 2} = observe a) (i : Nat) :
    (t.markCurrentInstr index).accounts[i]?.map observe = t.accounts[i]?.map observe := by
  unfold markCurrentInstr
  split <;> try rfl
  rename_i j _
  split <;> try rfl
  rename_i a found
  split <;> try rfl
  rename_i room
  change ((t.setAccount j _).accounts[i]?).map _ = _
  rw [t.accounts_setAccount found]
  by_cases eq : j = i
  · subst i
    simp [found, keep a (by omega)]
  · simp [eq]

/-- State seen by a top-level BPF entrypoint. Dispatch clears return data
after recording the trace and marking the instructions sysvar. -/
def bpfTopLevel (t : TxnCtx) (instr : InstrInfo) (index : Nat) : TxnCtx :=
  {t.topLevelContext instr index with returnData := {}}

theorem bpfTopLevel_context (t : TxnCtx) (instr : InstrInfo) (index : Nat) :
    t.bpfTopLevel instr index = {t.beginTopLevel instr index with
      accounts := (t.bpfTopLevel instr index).accounts
      stack := [⟨instr, t.instrLamports instr⟩], returnData := {}} :=
  congrArg (fun x : TxnCtx => {x with returnData := {}}) (markCurrentInstr_context _ _)

theorem bpfTopLevel_keys (t : TxnCtx) (instr : InstrInfo) (index : Nat) :
    (t.bpfTopLevel instr index).keys = t.keys := by
  have eq := congrArg TxnCtx.keys (t.bpfTopLevel_context instr index)
  exact eq

theorem bpfTopLevel_resizeDelta (t : TxnCtx) (instr : InstrInfo) (index : Nat) :
    (t.bpfTopLevel instr index).resizeDelta = t.resizeDelta := by
  have eq := congrArg TxnCtx.resizeDelta (t.bpfTopLevel_context instr index)
  exact eq

theorem bpfTopLevel_stack (t : TxnCtx) (instr : InstrInfo) (index : Nat) :
    (t.bpfTopLevel instr index).stack = [⟨instr, t.instrLamports instr⟩] :=
  congrArg TxnCtx.stack (markCurrentInstr_context _ _)

theorem bpfTopLevel_absent (t : TxnCtx) (instr : InstrInfo) (index : Nat)
    (absent : Pubkey.sysvarInstructions ∉ t.keys) :
    t.bpfTopLevel instr index = {t.beginTopLevel instr index with
      stack := [⟨instr, t.instrLamports instr⟩], returnData := {}} := by
  let raw := {t.beginTopLevel instr index with stack := [⟨instr, t.instrLamports instr⟩]}
  exact congrArg (fun x : TxnCtx => {x with returnData := {}}) (markCurrentInstr_absent raw index absent)

theorem bpfTopLevel_other (t : TxnCtx) (instr : InstrInfo) (index i : Nat)
    (other : t.keys[i]? ≠ some Pubkey.sysvarInstructions) : (t.bpfTopLevel instr index).accounts[i]? = t.accounts[i]? :=
  markCurrentInstr_other _ index i other

theorem bpfTopLevel_agrees (t : TxnCtx) (instr : InstrInfo) (index : Nat)
    (other : ∀ arg ∈ instr.accounts, t.keys[arg.indexInTxn]? ≠ some Pubkey.sysvarInstructions) :
    t.AgreesOn (t.bpfTopLevel instr index) instr :=
  ⟨t.bpfTopLevel_keys instr index,
    fun arg member => t.bpfTopLevel_other instr index _ (other arg member)⟩

/-- Preserve every observed slot, also when a transaction includes the
instructions sysvar and it is actually updated. -/
theorem bpfTopLevel_map (t : TxnCtx) (instr : InstrInfo) (index : Nat) (observe : Account → α)
    (keep : ∀ a : Account, 2 ≤ a.data.size →
      observe {a with data := storeLE a.data (a.data.size-2) (index%65536) 2} = observe a) :
    (t.bpfTopLevel instr index).accounts.map observe = t.accounts.map observe := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_map]
  exact markCurrentInstr_observe _ index observe keep i

theorem bpfTopLevel_lamports (t : TxnCtx) (instr : InstrInfo) (index i : Nat) :
    (t.bpfTopLevel instr index).accounts[i]?.map Account.lamports = t.accounts[i]?.map Account.lamports :=
  markCurrentInstr_observe _ index Account.lamports (fun _ _ => rfl) i

end TxnCtx

/-- Discharge push and pop around an otherwise successful dispatch. The
bound on the trace is checked before dispatch, and the postcondition of the
program supplies the balance check on pop. -/
theorem executeTopLevel_ok {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {cu index : Nat} {key : Pubkey}
    (empty : t.stack = []) (program : t.programKey? instr = some key) (room : t.trace.size < maxInstructionTraceLength)
    {out : InstrOutcome} (body : dispatch (executeInstrN (maxInstructionStackDepth-1) env) env
      (t.topLevelContext instr index) instr cu = out)
    (ok : out.result = .ok ()) (balanced : out.txn.pop.2 = .ok ()) :
    executeTopLevel env t instr cu index = {out with txn := out.txn.pop.1} := by
  have depth : maxInstructionStackDepth - (t.beginTopLevel instr index).stack.length =
      (maxInstructionStackDepth-1)+1 := by simp [TxnCtx.beginTopLevel, empty, maxInstructionStackDepth]
  rw [executeTopLevel, executeInstr, depth, executeInstrN, TxnCtx.push_topLevel instr index empty program room]
  simp only []
  rw [body]
  cases popped : out.txn.pop with
  | mk last check =>
    rw [popped] at balanced
    cases balanced
    simp [ok]

/-- Lift a successful BPF outcome through loader dispatch and both stack
operations. A program provides its stack and lamport frames. The runtime
may have marked the instructions sysvar before the program started. -/
theorem executeTopLevel_bpf_ok {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {cu index : Nat}
    {key : Pubkey} {rp : ReadyProgram} {deprecated : Bool}
    (empty : t.stack = []) (program : t.programKey? instr = some key) (room : t.trace.size < maxInstructionTraceLength)
    (target : env.bpfTarget? (t.topLevelContext instr index) instr = some (rp, deprecated))
    (out : InstrOutcome)
    (body : bpfExecute (executeInstrN (maxInstructionStackDepth-1) env) env
      (t.bpfTopLevel instr index) instr cu rp deprecated = out)
    (ok : out.result = .ok ())
    (stack : out.txn.stack = (t.bpfTopLevel instr index).stack)
    (lamports : ∀ i : Nat, out.txn.accounts[i]?.map Account.lamports =
      (t.bpfTopLevel instr index).accounts[i]?.map Account.lamports) :
    executeTopLevel env t instr cu index = {out with txn := {out.txn with stack := []}} := by
  have balanced := TxnCtx.instrLamports_congr
    (fun i => congrArg (·.getD 0) ((lamports i).trans (t.bpfTopLevel_lamports instr index i))) instr
  have popped : out.txn.pop = ({out.txn with stack := []}, .ok ()) := by
    simp [TxnCtx.pop, stack, TxnCtx.bpfTopLevel_stack, balanced]
  rw [executeTopLevel_ok empty program room ((dispatch_bpf target _ _).trans body) ok (popped ▸ rfl), popped]

/-- A successful top-level dispatch returned successfully from the selected
BPF image. Popping the instruction does not change its returned account table. -/
theorem bpf_of_topLevel_ok {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {cu index : Nat}
    {key : Pubkey} {rp : ReadyProgram} {deprecated : Bool}
    (empty : t.stack = []) (program : t.programKey? instr = some key) (room : t.trace.size < maxInstructionTraceLength)
    (target : env.bpfTarget? (t.topLevelContext instr index) instr = some (rp, deprecated))
    (ok : (executeTopLevel env t instr cu index).result = .ok ()) :
    let body := bpfExecute (executeInstrN (maxInstructionStackDepth-1) env) env
      (t.bpfTopLevel instr index) instr cu rp deprecated
    body.result = .ok () ∧ (executeTopLevel env t instr cu index).txn.accounts = body.txn.accounts := by
  let body := bpfExecute (executeInstrN (maxInstructionStackDepth-1) env) env
    (t.bpfTopLevel instr index) instr cu rp deprecated
  have depth : maxInstructionStackDepth - (t.beginTopLevel instr index).stack.length =
      (maxInstructionStackDepth-1)+1 := by simp [TxnCtx.beginTopLevel, empty, maxInstructionStackDepth]
  have dispatched := dispatch_bpf target (executeInstrN (maxInstructionStackDepth-1) env) cu
  change dispatch _ _ _ _ _ = body at dispatched
  rw [executeTopLevel, executeInstr, depth, executeInstrN, TxnCtx.push_topLevel instr index empty program room] at ok ⊢
  simp only [dispatched] at ok ⊢
  change _ ∧ _ = body.txn.accounts
  cases result : body.result with
  | gap _ | error _ =>
    simp [result] at ok
  | ok u =>
    have accounts : body.txn.pop.1.accounts = body.txn.accounts := by
      cases stack : body.txn.stack <;> simp [TxnCtx.pop, stack]
    cases popped : body.txn.pop with
    | mk final balanced =>
      rw [popped] at accounts
      cases balanced <;> simp_all [body]

end Svm
