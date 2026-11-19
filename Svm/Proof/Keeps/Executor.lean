import Svm.Proof.Keeps.Regions
import Svm.Proof.Keeps.Serialize
import Svm.Proof.Keeps.System
import Svm.Proof.Keeps.Vote
import Svm.Proof.Keeps.LoaderV3
import Svm.Spec.Runtime.Executor

/-!
# Executing an instruction keeps account-table properties

`executeInstr_keeps`: whatever program an instruction runs (a builtin, a
precompile, or sBPF code with every syscall and every nested invocation),
a property of the account table that survives storing an account still
holds afterwards.  With "the table has `n` accounts" for the property this
says that execution returns as many accounts as it was given.

The proof follows the executor: the VM loop changes the transaction
context only in syscalls; syscalls change it only through the account
operations, by running an invoked instruction, and by synchronising with
memory; an invoked instruction is handled by induction on the free depth
of the instruction stack.
-/

namespace Svm
variable {nx : ByteArray} {P : TxnCtx → Prop}

/-- The environment a syscall leaves. -/
def SyscallResult.env {σ : Type} : SyscallResult σ → σ
  | .ok _ env => env
  | .error _ _ env => env

/-- The environment a run leaves. -/
def Outcome.env {σ : Type} : Outcome σ → σ
  | .exit _ env => env
  | .fault _ _ env => env

/-- The VM loop keeps a property of its environment that every syscall
keeps. -/
theorem runFuel_env {σ : Type} {Q : σ → Prop} (p : Program) (h : SyscallHandler σ)
    (hh : ∀ key s env, Q env → Q (h key s env).env) :
    ∀ (fuel : Nat) (s : VmState) (env : σ), Q env → Q (runFuel p h fuel s env).env := by
  intro fuel
  induction fuel with
  | zero => intro s env hq; unfold runFuel; exact hq
  | succ n ih =>
    intro s env hq
    unfold runFuel
    split
    · exact ih _ _ hq
    · exact hq
    · exact hq
    · rename_i key s' _
      have := hh key s' env hq
      split
      · rename_i s'' env' he
        rw [he] at this
        exact ih _ _ this
      · rename_i f s'' env' he
        rw [he] at this
        exact this

/-- `P` of the transaction context; the region table is `r` and the
instruction `i0`. -/
abbrev CtxInv (P : TxnCtx → Prop) (r : Array RegionDesc) (i0 : InstrInfo) : InvokeCtx → Prop :=
  fun c => P c.txn ∧ c.regions = r ∧ c.instr = i0

/-- A syscall keeps `P`, the region table and the instruction, if the
instructions it invokes keep `P`. -/
theorem syscallHandler_keeps (hP : AcctInv nx P) {i0 : InstrInfo} (htop : OnTop P i0) {invoke : Invoker}
    (hinv : InvokerKeeps P invoke) {r : Array RegionDesc} (hr : Sys.NoAcct r ∨ Free P)
    (f : FeatureSet) (memCfg : MemCfg) (key : U32) (s : VmState) (ctx : InvokeCtx)
    (h : CtxInv P r i0 ctx) : CtxInv P r i0 (syscallHandler f memCfg invoke key s ctx).env := by
  unfold syscallHandler
  split
  · exact h
  · rename_i name _
    split
    · exact ⟨hP.other ctx.txn _ rfl rfl rfl h.1, h.2⟩
    · rename_i sc hsc
      have hmem : (name, sc) ∈ Sys.table invoke := by
        unfold Sys.byName? at hsc
        simp only [Option.map_eq_some_iff] at hsc
        obtain ⟨p, hp, rfl⟩ := hsc
        have := List.mem_of_find?_eq_some hp
        have hname := List.find?_some hp
        simp only [beq_iff_eq] at hname
        rw [← hname]; exact this
      have hk := Sys.table_inv hP htop hinv hr (name, sc) hmem
      have := (hk ((s.getReg 1).toNat) ((s.getReg 2).toNat) ((s.getReg 3).toNat)
        ((s.getReg 4).toNat) ((s.getReg 5).toNat)).keep { vm := s, ctx, memCfg } h
      split
      · rename_i res st he
        have e : st = (Sys.invoke sc { vm := s, ctx, memCfg }).2 := by rw [he]
        split <;> (rw [e]; exact this)

/-- Running a program keeps `P`, if the instructions it invokes do. -/
theorem run_keeps (hP : AcctInv nx P) {i0 : InstrInfo} (htop : OnTop P i0) {invoke : Invoker}
    (hinv : InvokerKeeps P invoke) {r : Array RegionDesc} (hr : Sys.NoAcct r ∨ Free P)
    (p : Program) (f : FeatureSet) (memCfg : MemCfg) (s : VmState) (ctx : InvokeCtx)
    (h : CtxInv P r i0 ctx) : CtxInv P r i0 (run p (syscallHandler f memCfg invoke) s ctx).env := by
  unfold run
  exact runFuel_env (Q := CtxInv P r i0) p _
    (fun key s env hq => syscallHandler_keeps hP htop hinv hr f memCfg key s env hq) _ s ctx h

theorem run_exit_keeps (hP : AcctInv nx P) {invoke : Invoker} (hinv : InvokerKeeps P invoke)
    {p : Program} {f : FeatureSet} {memCfg : MemCfg} {s s' : VmState} {ctx ctx' : InvokeCtx}
    (htop : OnTop P ctx.instr) (hr : Sys.NoAcct ctx.regions ∨ Free P)
    (he : run p (syscallHandler f memCfg invoke) s ctx = .exit s' ctx') (h : P ctx.txn) : P ctx'.txn := by
  have := run_keeps hP htop hinv hr p f memCfg s ctx ⟨h, rfl, rfl⟩
  rw [he] at this; exact this.1

theorem run_fault_keeps (hP : AcctInv nx P) {invoke : Invoker} (hinv : InvokerKeeps P invoke)
    {p : Program} {f : FeatureSet} {memCfg : MemCfg} {s s' : VmState} {ctx ctx' : InvokeCtx} {flt : Fault}
    (htop : OnTop P ctx.instr) (hr : Sys.NoAcct ctx.regions ∨ Free P)
    (he : run p (syscallHandler f memCfg invoke) s ctx = .fault flt s' ctx') (h : P ctx.txn) :
    P ctx'.txn := by
  have := run_keeps hP htop hinv hr p f memCfg s ctx ⟨h, rfl, rfl⟩
  rw [he] at this; exact this.1

/-- Without `virtual_address_space_adjustments` a serialization has no
account regions. -/
theorem serialize_noAcct {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo} {dep : Bool}
    {sr : Serialized} (he : serializeParameters cfg t instr dep = .ok sr) (hv : cfg.vasAdjust = false) :
    Sys.NoAcct sr.regions :=
  (Serialize.run_regions cfg t instr dep hv).out sr he

/-- `P` may be relied on across what a program does to memory: the
feature that lets memory writes reach accounts is off, or `P` survives any
store. -/
def MemSafe (P : TxnCtx → Prop) (f : FeatureSet) : Prop :=
  f.active .virtual_address_space_adjustments = false ∨ Free P

/-- Running an sBPF program, from serialization to writing its output
back, keeps `P`. -/
theorem bpfExecute_keeps (hP : AcctInv nx P) {invoke : Invoker} (hinv : InvokerKeeps P invoke)
    (env : ExecEnv) (hm : MemSafe P env.features) (t : TxnCtx) (instr : InstrInfo)
    (htop : OnTop P instr) (cu : Nat) (rp : ReadyProgram) (isDeprecated : Bool) (h : P t) :
    P (bpfExecute invoke env t instr cu rp isDeprecated).txn := by
  unfold bpfExecute
  simp only [bpfReturn, Id.run, bind, pure]
  split
  · rename_i sr hsr
    have hr : Sys.NoAcct sr.regions ∨ Free P := by
      rcases hm with hv | hf
      · exact Or.inl (serialize_noAcct hsr hv)
      · exact Or.inr hf
    repeat' split
    all_goals first
      | exact h
      | exact pullAccounts_keep hP _ _ _ hr
          (run_exit_keeps hP hinv htop hr ‹run _ _ _ _ = Outcome.exit _ _› h)
      | exact pullAccounts_keep hP _ _ _ hr
          (run_fault_keeps hP hinv htop hr ‹run _ _ _ _ = Outcome.fault _ _ _› h)
      | exact deserializeParameters_keep hP _ _ htop _ _ _
          (pullAccounts_keep hP _ _ _ hr
            (run_exit_keeps hP hinv htop hr ‹run _ _ _ _ = Outcome.exit _ _› h))
  · exact h

theorem bpfLoaderExecute_keeps (hP : AcctInv nx P) {invoke : Invoker} (hinv : InvokerKeeps P invoke)
    (env : ExecEnv) (hm : MemSafe P env.features) (t : TxnCtx) (instr : InstrInfo)
    (htop : OnTop P instr) (cu : Nat) (h : P t) :
    P (bpfLoaderExecute invoke env t instr cu).txn := by
  unfold bpfLoaderExecute
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | exact h
    | exact bpfExecute_keeps hP hinv _ hm _ _ htop _ _ _ h
    | exact (LoaderV3.process_inv hP instr
        { features := env.features, sysvars := env.sysvars, invoke } htop hinv).keep_of_eq
          (by assumption) h

/-- The program ids that are not the system program's. -/
theorem bpfLoaders_not_system : bpfLoaders.contains Pubkey.systemProgram = false := by decide

theorem vote_ne_system : Pubkey.voteProgram ≠ Pubkey.systemProgram := by decide

/-- Running the program an instruction names keeps `P`.  `htop`: the
instruction is on top of the stack.  Under a `Strict` property the code
that runs for a key other than the system program's knows that it is not
the system program. -/
theorem dispatch_keeps (hP : AcctInv nx P) {invoke : Invoker} (hinv : InvokerKeeps P invoke)
    (env : ExecEnv) (hnx : nx = System.durableNonce env.lastBlockhash.1)
    (hm : MemSafe P env.features) (t : TxnCtx) (instr : InstrInfo)
    (htop : Top P instr) (cu : Nat) (h : P t) :
    P (dispatch invoke env t instr cu).txn := by
  have h' : P { t with returnData := {} } := hP.other t _ rfl rfl rfl h
  unfold dispatch
  simp only []
  split
  · rename_i key prog hkey hprog
    split
    · exact h
    · split
      · exact h
      · rename_i k hk
        -- Code other than the system program's runs for another key.
        have hns : k ≠ Pubkey.systemProgram → NotSys P := by
          intro hne hs t' ht' hrun
          obtain ⟨K, hK⟩ := hs
          rw [TxnCtx.running_of_top (htop t' ht')] at hrun
          have hkeys : t'.keys = t.keys := (hK t' ht').1.trans (hK t h).1.symm
          have hsys : key = Pubkey.systemProgram := by
            unfold TxnCtx.programKey? at hrun hkey
            rw [hkeys, hkey] at hrun
            exact Option.some.inj hrun
          have hnat : prog.owner = Pubkey.nativeLoader :=
            (hK t h).2 instr.programIdx prog (by unfold TxnCtx.programKey? at hkey; rw [hkey, hsys]) hprog
          simp only [hnat, ite_true, Option.some.injEq] at hk
          exact hne (hk ▸ hsys)
        split
        · rename_i hb
          have hne : k ≠ Pubkey.systemProgram := by
            intro e
            rw [e, bpfLoaders_not_system] at hb
            exact Bool.false_ne_true hb
          exact bpfLoaderExecute_keeps hP hinv _ hm _ _ ⟨htop, hns hne⟩ _ h'
        · split
          · split <;> exact h'
          · split
            · let senv : System.Env :=
                { sysvars := env.sysvars, lastBlockhash := env.lastBlockhash
                  allowPrefund := env.features.active .create_account_allow_prefund }
              repeat' split
              all_goals first
                | exact h'
                | exact ((System.execute_inv hP htop senv hnx instr.data).keep_of_eq (by assumption) ⟨h', rfl⟩).1
            · split
              · rename_i hv
                have hne : k ≠ Pubkey.systemProgram := hv ▸ vote_ne_system
                repeat' split
                all_goals exact (Vote.process_inv hP instr _ ⟨htop, hns hne⟩).keep_of_eq (by assumption) h'
              · split <;> exact h
  · exact h

/-! ## The instruction stack -/

/-- A property of the accounts and keys that survives every store the
account rules allow and does not depend on the instruction stack.  As for
`AcctInv`, a `Strict` property need only survive those stores of the
system program that have the content it writes. -/
structure AcctRule (nx : ByteArray) (G : TxnCtx → Prop) : Prop where
  set : ∀ t idx a, Just t idx a →
    (Strict G → t.running = some Pubkey.systemProgram → SysContent nx t idx a) → G t →
    G (t.setAccount idx a)
  frame : ∀ t t' : TxnCtx, t'.accounts = t.accounts → t'.keys = t.keys → G t → G t'

/-- `G`, with the instruction stack `S`. -/
def Framed (G : TxnCtx → Prop) (S : List InstrFrame) : TxnCtx → Prop :=
  fun t => G t ∧ t.stack = S

variable {G : TxnCtx → Prop}

theorem framed_inv (hG : AcctRule nx G) (S : List InstrFrame) : AcctInv nx (Framed G S) where
  set := fun t idx a hj hc h =>
    ⟨hG.set t idx a hj (fun ⟨K, hK⟩ hr => hc ⟨K, fun t' ht' => hK t' ht'.1⟩ hr) h.1, h.2⟩
  other := fun t t' ha hk hs h => ⟨hG.frame t t' ha hk h.1, hs.trans h.2⟩

theorem framed_top (f : InstrFrame) (S : List InstrFrame) : Top (Framed G (f :: S)) f.instr := by
  intro t h
  rw [h.2]; rfl

theorem framed_memSafe {fs : FeatureSet} (hm : MemSafe G fs) (S : List InstrFrame) :
    MemSafe (Framed G S) fs := by
  rcases hm with hv | hf
  · exact Or.inl hv
  · exact Or.inr fun t idx a h => ⟨hf t idx a h.1, h.2⟩

/-- An instruction that was pushed: its outcome is the dispatch's, with the
instruction popped; it succeeds only if the dispatch did. -/
theorem executeInstrN_succ (free : Nat) (env : ExecEnv) (t t1 : TxnCtx) (instr : InstrInfo) (cu : Nat)
    (hpush : t.push instr = .ok t1) :
    (executeInstrN (free + 1) env t instr cu).txn
        = (dispatch (executeInstrN free env) env t1 instr cu).txn.pop.1 ∧
    ((executeInstrN (free + 1) env t instr cu).result = .ok () →
      (dispatch (executeInstrN free env) env t1 instr cu).result = .ok ()) := by
  unfold executeInstrN
  simp only [hpush]
  generalize dispatch (executeInstrN free env) env t1 instr cu = o
  cases hp : o.txn.pop with
  | mk t' bal =>
    simp only []
    split
    · exact ⟨rfl, fun h => by cases h⟩
    · exact ⟨rfl, fun h => h⟩

/-- An instruction that cannot be pushed fails. -/
theorem executeInstrN_push_error (free : Nat) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat)
    {e : InstrError} (hpush : t.push instr = .error e) :
    (executeInstrN (free + 1) env t instr cu).result = .error e := by
  unfold executeInstrN
  simp only [hpush]

/-- Executing an instruction, with everything it invokes, keeps `G` and
leaves the instruction stack as it found it. -/
theorem executeInstrN_keeps (env : ExecEnv)
    (hG : AcctRule (System.durableNonce env.lastBlockhash.1) G) (hm : MemSafe G env.features) :
    ∀ free S, InvokerKeeps (Framed G S) (executeInstrN free env) := by
  intro free
  induction free with
  | zero =>
    intro S t instr cu h
    unfold executeInstrN
    split <;> exact h
  | succ n ih =>
    intro S t instr cu h
    unfold executeInstrN
    split
    · exact h
    · rename_i t1 hpush
      -- The frame of this instruction is on top for as long as its program runs.
      let f : InstrFrame := { instr, startLamports := t.instrLamports instr }
      have h0 : Framed G (f :: S) { t with stack := f :: t.stack } :=
        ⟨hG.frame t _ rfl rfl h.1, by rw [h.2]⟩
      have h1 : Framed G (f :: S) t1 := by
        rw [TxnCtx.push_ok hpush]
        exact TxnCtx.markCurrentInstr_keep (framed_inv hG (f :: S)) _ h0
      have h2 := dispatch_keeps (framed_inv hG (f :: S)) (ih (f :: S)) env rfl (framed_memSafe hm _)
        t1 instr (framed_top f S) cu h1
      have h3 : Framed G S (dispatch (executeInstrN n env) env t1 instr cu).txn.pop.1 := by
        generalize (dispatch (executeInstrN n env) env t1 instr cu).txn = tt at h2
        unfold TxnCtx.pop
        rw [h2.2]
        exact ⟨hG.frame tt _ rfl rfl h2.1, rfl⟩
      simp only []
      split <;> exact h3

theorem executeInstr_keeps (env : ExecEnv)
    (hG : AcctRule (System.durableNonce env.lastBlockhash.1) G) (hm : MemSafe G env.features)
    (S : List InstrFrame) : InvokerKeeps (Framed G S) (executeInstr env) :=
  fun t instr cu h => executeInstrN_keeps env hG hm _ S t instr cu h

theorem executeTopLevel_keeps (env : ExecEnv)
    (hG : AcctRule (System.durableNonce env.lastBlockhash.1) G) (hm : MemSafe G env.features)
    (S : List InstrFrame) (t : TxnCtx) (instr : InstrInfo) (cu index : Nat) (h : Framed G S t) :
    Framed G S (executeTopLevel env t instr cu index).txn :=
  executeInstr_keeps env hG hm S _ instr cu
    (TxnCtx.beginTopLevel_keep (framed_inv hG S) instr index h)

end Svm
