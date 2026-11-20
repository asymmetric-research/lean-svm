import Svm.Proof.SyscallEffects
import Svm.Proof.Exec.Syscall

/-! The runtime syscall handler satisfies the proof semantics, including
logging, abort, memset and sysvar reads. Adapted from the
proof at ptoken commit 2f89efb. -/

namespace Svm

theorem Machine.setReg_getReg_self (m : Machine) (r : Reg) : m.setReg r (m.getReg r) = m := by
  cases m
  simp [Machine.setReg, Machine.getReg]

theorem Machine.setReg_setReg (m : Machine) (r : Reg) (v w : U64) :
    (m.setReg r v).setReg r w = m.setReg r w := by
  simp [Machine.setReg]

namespace Sys

/-- `x` leaves the machine as it was, except for r0, and the sysvars as
they were: whether it succeeds or fails, the machine it ends with is the
one it started with, with some value in r0.  (The compute units are not
part of the machine.) -/
def Frames {α : Type} (x : SysM α) : Prop :=
  ∀ s : SysState, (∃ v, (x.run.run s).2.vm.toMachine = s.vm.toMachine.setReg 0 v) ∧
    (x.run.run s).2.ctx.sysvars = s.ctx.sysvars

theorem Frames.pure {α : Type} (a : α) : Frames (Pure.pure a : SysM α) :=
  fun s => ⟨⟨s.vm.toMachine.getReg 0, (Machine.setReg_getReg_self _ _).symm⟩, rfl⟩

theorem Frames.throw {α : Type} (e : Halt SyscallErr) : Frames (throw e : SysM α) :=
  fun s => ⟨⟨s.vm.toMachine.getReg 0, (Machine.setReg_getReg_self _ _).symm⟩, rfl⟩

theorem Frames.bind {α β : Type} {x : SysM α} {f : α → SysM β} (hx : Frames x)
    (hf : ∀ a, Frames (f a)) : Frames (x >>= f) := by
  intro s
  obtain ⟨⟨v, hv⟩, hc⟩ := hx s
  rw [ExceptT.run_bind, StateT.run_bind]
  generalize x.run.run s = r at hv hc ⊢
  obtain ⟨res, s₁⟩ := r
  cases res with
  | error e => exact ⟨⟨v, hv⟩, hc⟩
  | ok a =>
    obtain ⟨⟨w, hw⟩, hc'⟩ := hf a s₁
    refine ⟨⟨w, ?_⟩, ?_⟩
    · show ((f a).run.run s₁).2.vm.toMachine = _
      rw [hw, show s₁.vm.toMachine = s.vm.toMachine.setReg 0 v from hv, Machine.setReg_setReg]
    · show ((f a).run.run s₁).2.ctx.sysvars = _
      rw [hc']
      exact hc

/-- An action that leaves the state as it is. -/
theorem Frames.of_state_eq {α : Type} {x : SysM α} (h : ∀ s, (x.run.run s).2 = s) : Frames x :=
  fun s => ⟨⟨s.vm.toMachine.getReg 0, by rw [h, Machine.setReg_getReg_self]⟩, by rw [h]⟩

theorem Frames.get : Frames (get : SysM SysState) := .of_state_eq fun _ => rfl
theorem Frames.getCtx : Frames getCtx := .of_state_eq fun _ => rfl
theorem Frames.getMem : Frames getMem := .of_state_eq fun _ => rfl
theorem Frames.checkAlign : Frames checkAlign := .of_state_eq fun _ => rfl

theorem Frames.charge (c : Nat) : Frames (charge c) := by
  intro s
  have e : (Sys.charge c).run.run s = ((if c > s.vm.cu then
      (do set { s with vm := { s.vm with cu := 0 } }
          Sys.fail (SyscallErr.instr .computationalBudgetExceeded))
    else set { s with vm := { s.vm with cu := s.vm.cu - c } } : SysM Unit).run.run s) := rfl
  rw [e]
  refine ⟨⟨s.vm.toMachine.getReg 0, ?_⟩, ?_⟩
  · rw [Machine.setReg_getReg_self]
    split <;> rfl
  · split <;> rfl

theorem Frames.setR0 (x : Nat) : Frames (setR0 x) :=
  fun _ => ⟨⟨UInt64.ofNat x, rfl⟩, rfl⟩

/-- A change of the context that is not a change of the sysvars. -/
theorem Frames.modifyCtx (f : InvokeCtx → InvokeCtx) (hf : ∀ c, (f c).sysvars = c.sysvars) :
    Frames (modifyCtx f) :=
  fun s => ⟨⟨s.vm.toMachine.getReg 0, (Machine.setReg_getReg_self _ _).symm⟩, hf _⟩

/-- Take a `do` block apart: each of its steps keeps the frame. -/
macro "frames" : tactic =>
  `(tactic| repeat' (first
      | exact Frames.pure _ | exact Frames.throw _ | exact Frames.get | exact Frames.getCtx
      | exact Frames.getMem | exact Frames.checkAlign | exact Frames.charge _
      | exact Frames.setR0 _ | exact Frames.modifyCtx _ (fun _ => rfl)
      | refine Frames.bind ?_ (fun _ => ?_) | split))

theorem Frames.finishTranslate (l? : Option Loc) (vaddr sz align : Nat) (store : Bool) :
    Frames (finishTranslate l? vaddr sz align store) := by
  unfold Sys.finishTranslate
  frames

theorem Frames.ld (vaddr align sz : Nat) : Frames (ld vaddr align sz) := by
  unfold Sys.ld
  frames
  all_goals exact Frames.finishTranslate _ _ _ _ _

theorem Frames.sliceLd (vaddr align sz : Nat) : Frames (sliceLd vaddr align sz) := by
  unfold Sys.sliceLd
  frames
  all_goals exact Frames.ld _ _ _

theorem Frames.readBytes (l : Loc) (n : Nat) : Frames (readBytes l n) := by
  unfold Sys.readBytes
  frames

theorem Frames.readSlice (l : Option Loc) (n : Nat) : Frames (readSlice l n) := by
  unfold Sys.readSlice
  frames
  all_goals exact Frames.readBytes _ _

theorem Frames.translateString (vaddr sz : Nat) : Frames (translateString vaddr sz) := by
  unfold Sys.translateString
  frames
  all_goals first | exact Frames.sliceLd _ _ _ | exact Frames.readSlice _ _

theorem Frames.log (a b c d e : Nat) : Frames (log a b c d e) := by
  unfold Sys.log
  frames
  all_goals first | exact Frames.sliceLd _ _ _ | exact Frames.readSlice _ _

theorem Frames.log64 (a b c d e : Nat) : Frames (log64 a b c d e) := by
  unfold Sys.log64
  frames

theorem Frames.logComputeUnits (a b c d e : Nat) : Frames (logComputeUnits a b c d e) := by
  unfold Sys.logComputeUnits
  frames

theorem Frames.logPubkey (a b c d e : Nat) : Frames (logPubkey a b c d e) := by
  unfold Sys.logPubkey
  frames
  all_goals exact Frames.finishTranslate _ _ _ _ _

/-- `sol_set_return_data` changes nothing of the machine but r0: the data
goes to the transaction. -/
theorem Frames.setReturnData (a b c d e : Nat) : Frames (setReturnData a b c d e) := by
  unfold Sys.setReturnData
  frames
  all_goals first
    | exact Frames.sliceLd _ _ _
    | exact Frames.readSlice _ _

/-- `x` does not succeed. -/
def NeverOk {α : Type} (x : SysM α) : Prop :=
  ∀ s : SysState, ∃ e, (x.run.run s).1 = .error e

theorem NeverOk.throw {α : Type} (e : Halt SyscallErr) : NeverOk (MonadExcept.throw e : SysM α) :=
  fun _ => ⟨e, rfl⟩

theorem NeverOk.bind {α β : Type} {x : SysM α} {f : α → SysM β} (hf : ∀ a, NeverOk (f a)) :
    NeverOk (x >>= f) := by
  intro s
  rw [ExceptT.run_bind, StateT.run_bind]
  generalize x.run.run s = r
  obtain ⟨res, s₁⟩ := r
  cases res with
  | error e => exact ⟨e, rfl⟩
  | ok a => exact hf a s₁

theorem NeverOk.abort (a b c d e : Nat) : NeverOk (abort a b c d e) := NeverOk.throw _

theorem NeverOk.panic (a b c d e : Nat) : NeverOk (panic a b c d e) := by
  unfold Sys.panic
  exact NeverOk.bind fun _ => NeverOk.bind fun _ => NeverOk.throw _

/-! ## A syscall that writes memory: `sol_memset_`

What a syscall's body does when it succeeds is worked out one action after
the other (`Post`): the actions that fail on the way do not matter. -/

/-- If `x`, run from `s`, succeeds, then `Q` holds of what it returns and
the state it leaves. -/
def Post {α : Type} (x : SysM α) (s : SysState) (Q : α → SysState → Prop) : Prop :=
  ∀ a s', x.run.run s = (.ok a, s') → Q a s'

theorem Post.pure {α : Type} {a : α} {s : SysState} {Q : α → SysState → Prop} (h : Q a s) :
    Post (Pure.pure a : SysM α) s Q := by
  intro a' s' e
  cases e
  exact h

theorem Post.throw {α : Type} {e : Halt SyscallErr} {s : SysState} {Q : α → SysState → Prop} :
    Post (MonadExcept.throw e : SysM α) s Q := by
  intro a' s' h
  cases h

theorem Post.bind {α β : Type} {x : SysM α} {f : α → SysM β} {s : SysState}
    {Q : β → SysState → Prop} (h : Post x s fun a s₁ => Post (f a) s₁ Q) : Post (x >>= f) s Q := by
  intro b s' e
  rw [ExceptT.run_bind, StateT.run_bind] at e
  generalize hr : x.run.run s = r at e
  obtain ⟨res, s₁⟩ := r
  cases res with
  | error err => cases e
  | ok a => exact h a s₁ hr b s' e


theorem Post.of_get {s : SysState} {Q : SysState → SysState → Prop} (h : Q s s) :
    Post (get : SysM SysState) s Q := by
  intro a s' e
  have e' : (get : SysM SysState).run.run s = (.ok s, s) := rfl
  rw [e'] at e
  cases e
  exact h

theorem Post.of_set {s s₂ : SysState} {Q : Unit → SysState → Prop} (h : Q () s₂) :
    Post (set s₂ : SysM Unit) s Q := by
  intro a s' e
  have e' : (set s₂ : SysM Unit).run.run s = (.ok (), s₂) := rfl
  rw [e'] at e
  cases e
  exact h

theorem Post.of_modify {s : SysState} {f : SysState → SysState} {Q : Unit → SysState → Prop}
    (h : Q () (f s)) : Post (modify f : SysM Unit) s Q := by
  intro a s' e
  have e' : (modify f : SysM Unit).run.run s = (.ok (), f s) := rfl
  rw [e'] at e
  cases e
  exact h

theorem Post.ite {α : Type} {c : Prop} [Decidable c] {x y : SysM α} {s : SysState}
    {Q : α → SysState → Prop} (hx : c → Post x s Q) (hy : ¬ c → Post y s Q) :
    Post (if c then x else y) s Q := by
  by_cases h : c
  · rw [ite_eq_left h]; exact hx h
  · rw [ite_eq_right h]; exact hy h

/-- The state with another machine. -/
def withMachine (s : SysState) (m : Machine) : SysState :=
  { s with vm := { s.vm with toMachine := m } }

theorem Post.of_setR0 {x : Nat} {s : SysState} {Q : Unit → SysState → Prop}
    (h : Q () (withMachine s (s.vm.toMachine.setReg 0 (UInt64.ofNat x)))) :
    Post (Sys.setR0 x) s Q :=
  Post.of_modify h

theorem Post.of_setMem {m : Memory} {s : SysState} {Q : Unit → SysState → Prop}
    (h : Q () (withMachine s (s.vm.toMachine.setMem m))) : Post (Sys.setMem m) s Q :=
  Post.of_modify h

theorem Post.of_getMem {s : SysState} {Q : Memory → SysState → Prop} (h : Q s.vm.mem s) :
    Post Sys.getMem s Q := by
  unfold Sys.getMem
  exact Post.bind (Post.of_get (Post.pure h))

/-- Charging compute units changes nothing of the machine. -/
theorem Post.of_charge {c : Nat} {s : SysState} {Q : Unit → SysState → Prop}
    (h : ∀ cu, Q () { s with vm := { s.vm with cu := cu } }) : Post (Sys.charge c) s Q := by
  unfold Sys.charge
  refine Post.bind (Post.of_get ?_)
  refine Post.ite (fun _ => ?_) (fun _ => ?_)
  · exact Post.bind (Post.of_set Post.throw)
  · exact Post.of_set (h _)


theorem Post.of_chargeMemOp {sz : Nat} {s : SysState} {Q : Unit → SysState → Prop}
    (h : ∀ cu, Q () { s with vm := { s.vm with cu := cu } }) : Post (Sys.chargeMemOp sz) s Q :=
  Post.of_charge h

theorem Post.of_checkAlign {s : SysState} {Q : Bool → SysState → Prop}
    (h : ∀ a, Q a s) : Post Sys.checkAlign s Q := by
  unfold Sys.checkAlign
  exact Post.bind (Post.of_get (Post.pure (h _)))

/-- A write is made ready: the memory may grow, nothing else changes. -/
theorem Post.of_touchSt {vaddr sz : Nat} {s : SysState} {Q : Unit → SysState → Prop}
    (h : Q () (withMachine s (s.vm.toMachine.setMem
      (s.vm.mem.growForWrite s.memCfg (UInt64.ofNat vaddr) sz)))) :
    Post (Sys.touchSt vaddr sz) s Q := by
  unfold Sys.touchSt
  refine Post.bind (Post.of_get ?_)
  refine Post.bind (Post.of_setMem ?_)
  split
  · exact Post.ite (fun _ => Post.throw) (fun _ => Post.pure h)
  · exact Post.throw

/-- The tail of a translation: it returns the place found, and changes
nothing. -/
theorem Post.of_finishTranslate {l? : Option Loc} {vaddr sz align : Nat} {store : Bool}
    {s : SysState} {Q : Loc → SysState → Prop} (h : ∀ l, l? = some l → Q l s) :
    Post (Sys.finishTranslate l? vaddr sz align store) s Q := by
  unfold Sys.finishTranslate
  split
  · rename_i l
    refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
    refine Post.bind (Post.of_checkAlign fun a => ?_)
    refine Post.bind (Post.of_getMem ?_)
    exact Post.ite (fun _ => Post.bind Post.throw) (fun _ => Post.pure (h l rfl))
  · exact Post.throw

/-- Translating a range for writing: the memory may grow, and the place is
where the grown memory maps the range. -/
theorem Post.of_st {vaddr align sz : Nat} {s : SysState} {Q : Loc → SysState → Prop}
    (h : ∀ l, (s.vm.mem.growForWrite s.memCfg (UInt64.ofNat vaddr) sz).translate s.memCfg
        (UInt64.ofNat vaddr) sz true = some l →
      Q l (withMachine s (s.vm.toMachine.setMem
        (s.vm.mem.growForWrite s.memCfg (UInt64.ofNat vaddr) sz)))) :
    Post (Sys.st vaddr align sz) s Q := by
  unfold Sys.st
  refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
  refine Post.bind (Post.of_get ?_)
  refine Post.bind (Post.of_setMem ?_)
  exact Post.of_finishTranslate h

/-- The same for a slice that is not empty. -/
theorem Post.of_sliceSt {vaddr align sz : Nat} {s : SysState} {Q : Option Loc → SysState → Prop}
    (hsz : sz ≠ 0)
    (h : ∀ l, (s.vm.mem.growForWrite s.memCfg (UInt64.ofNat vaddr) sz).translate s.memCfg
        (UInt64.ofNat vaddr) sz true = some l →
      Q (some l) (withMachine s (s.vm.toMachine.setMem
        (s.vm.mem.growForWrite s.memCfg (UInt64.ofNat vaddr) sz)))) :
    Post (Sys.sliceSt vaddr align sz) s Q := by
  unfold Sys.sliceSt
  refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
  refine Post.ite (fun h0 => absurd h0 hsz) (fun _ => ?_)
  exact Post.bind (Post.of_st fun l hl => Post.pure (h l hl))

theorem Post.of_writeBytes {l : Loc} {b : ByteArray} {s : SysState} {Q : Unit → SysState → Prop}
    (h : Q () (withMachine s (s.vm.toMachine.setMem
      (s.vm.mem.setBytes l.region (b.copySlice 0 (s.vm.mem.bytes l.region) l.off b.size))))) :
    Post (Sys.writeBytes l b) s Q := by
  unfold Sys.writeBytes
  exact Post.bind (Post.of_getMem (Post.of_setMem h))


/-- Translating one range that is a slice and not empty, for writing. -/
theorem translateMut_slice (dst sz : Nat) (hsz : sz ≠ 0) :
    translateMut [{ vaddr := dst, align := 1, sz, isSlice := true }] = (do
      touchSt dst sz
      let l ← sliceSt dst 1 sz
      pure [l]) := by
  unfold translateMut
  simp [hsz]

/-- `sol_memset_`, when it succeeds: r0 is 0 and, unless the length is 0,
the bytes where the memory map puts the range are the byte asked for. -/
theorem memset_post (dst c sz a b : Nat) (s : SysState) :
    Post (Sys.memset dst c sz a b) s fun _ s' => s'.ctx = s.ctx ∧
      ((sz = 0 ∧ s'.vm.toMachine = s.vm.toMachine.setReg 0 0) ∨
      ∃ l : Loc,
        ((s.vm.mem.growForWrite s.memCfg (UInt64.ofNat dst) sz).growForWrite s.memCfg
          (UInt64.ofNat dst) sz).translate s.memCfg (UInt64.ofNat dst) sz true = some l ∧
        s'.vm.toMachine = (s.vm.toMachine.setReg 0 0).setMem
          (((s.vm.mem.growForWrite s.memCfg (UInt64.ofNat dst) sz).growForWrite s.memCfg
              (UInt64.ofNat dst) sz).setBytes l.region
            ((ByteArray.mk (Array.replicate sz (UInt8.ofNat (c % 256)))).copySlice 0
              (((s.vm.mem.growForWrite s.memCfg (UInt64.ofNat dst) sz).growForWrite s.memCfg
                (UInt64.ofNat dst) sz).bytes l.region) l.off
              (ByteArray.mk (Array.replicate sz (UInt8.ofNat (c % 256)))).size))) := by
  unfold Sys.memset
  refine Post.bind (Post.of_setR0 ?_)
  refine Post.bind (Post.of_chargeMemOp fun cu => ?_)
  refine Post.ite (fun h0 => Post.pure ⟨rfl, Or.inl ⟨h0, rfl⟩⟩) (fun hsz => ?_)
  rw [translateMut_slice dst sz hsz]
  refine Post.bind ?_
  refine Post.bind (Post.of_touchSt ?_)
  refine Post.bind (Post.of_sliceSt hsz fun l hl => ?_)
  refine Post.pure ?_
  show Post (Sys.writeSlice (some l) _) _ _
  unfold Sys.writeSlice
  exact Post.of_writeBytes ⟨rfl, Or.inr ⟨l, hl, rfl⟩⟩

/-- The specification's `sol_memset_`, where it succeeds, does what
`Memset` says. -/
theorem memset_within (st : SysState) (hok : (Sys.invoke Sys.memset st).1 = .ok ()) :
    (Sys.invoke Sys.memset st).2.ctx = st.ctx ∧
      Memset st.memCfg st.vm.toMachine (Sys.invoke Sys.memset st).2.vm.toMachine := by
  have e : (Sys.memset (st.vm.getReg 1).toNat (st.vm.getReg 2).toNat (st.vm.getReg 3).toNat
      (st.vm.getReg 4).toNat (st.vm.getReg 5).toNat).run.run st =
      (.ok (), (Sys.invoke Sys.memset st).2) :=
    Prod.ext hok rfl
  exact memset_post _ _ _ _ _ st () _ e

/-! ## A syscall that reads the runtime: `sol_get_sysvar` -/

theorem Post.of_forall {α : Type} {x : SysM α} {s : SysState} {Q : α → SysState → Prop}
    (h : ∀ a s', Q a s') : Post x s Q :=
  fun a s' _ => h a s'

theorem Post.of_getCtx {s : SysState} {Q : InvokeCtx → SysState → Prop} (h : Q s.ctx s) :
    Post Sys.getCtx s Q := by
  unfold Sys.getCtx
  exact Post.bind (Post.of_get (Post.pure h))

/-- Translating a range for reading changes nothing. -/
theorem Post.of_ld {vaddr align sz : Nat} {s : SysState} {Q : Loc → SysState → Prop}
    (h : ∀ l, s.vm.mem.translate s.memCfg (UInt64.ofNat vaddr) sz false = some l → Q l s) :
    Post (Sys.ld vaddr align sz) s Q := by
  unfold Sys.ld
  refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
  refine Post.bind (Post.of_get ?_)
  exact Post.of_finishTranslate h

theorem Post.of_readBytes {l : Loc} {n : Nat} {s : SysState} {Q : ByteArray → SysState → Prop}
    (h : Q ((s.vm.mem.bytes l.region).extract l.off (l.off + n)) s) :
    Post (Sys.readBytes l n) s Q := by
  unfold Sys.readBytes
  exact Post.bind (Post.of_getMem (Post.pure h))

/-- A case distinction on a value that may be missing. -/
theorem Post.option {α β : Type} {d : Option β} {x : SysM α} {f : β → SysM α} {s : SysState}
    {Q : α → SysState → Prop} (hn : d = none → Post x s Q)
    (hs : ∀ b, d = some b → Post (f b) s Q) :
    Post (match d with | none => x | some b => f b) s Q := by
  cases d with
  | none => exact hn rfl
  | some b => exact hs b rfl

/-- `sol_get_sysvar` with a length that is not 0, when it succeeds: the
context is as it was, and the machine is what `GetSysvar` says. -/
theorem getSysvar_post (idVaddr out offset sz a : Nat) (s : SysState) (hsz : sz ≠ 0) :
    Post (Sys.getSysvar idVaddr out offset sz a) s fun _ s' => s'.ctx = s.ctx ∧
      ∃ l idLoc : Loc,
        ((s.vm.mem.growForWrite s.memCfg (UInt64.ofNat out) sz).growForWrite s.memCfg
          (UInt64.ofNat out) sz).translate s.memCfg (UInt64.ofNat out) sz true = some l ∧
        ((s.vm.mem.growForWrite s.memCfg (UInt64.ofNat out) sz).growForWrite s.memCfg
          (UInt64.ofNat out) sz).translate s.memCfg (UInt64.ofNat idVaddr) 32 false =
            some idLoc ∧
        match s.ctx.sysvars.byId
          ((((s.vm.mem.growForWrite s.memCfg (UInt64.ofNat out) sz).growForWrite s.memCfg
            (UInt64.ofNat out) sz).bytes idLoc.region).extract idLoc.off (idLoc.off + 32)) with
        | none => s'.vm.toMachine = (s.vm.toMachine.setMem
            ((s.vm.mem.growForWrite s.memCfg (UInt64.ofNat out) sz).growForWrite s.memCfg
              (UInt64.ofNat out) sz)).setReg 0 2
        | some data =>
          if offset + sz > data.size then s'.vm.toMachine = (s.vm.toMachine.setMem
            ((s.vm.mem.growForWrite s.memCfg (UInt64.ofNat out) sz).growForWrite s.memCfg
              (UInt64.ofNat out) sz)).setReg 0 1
          else s'.vm.toMachine = (s.vm.toMachine.setMem
            (((s.vm.mem.growForWrite s.memCfg (UInt64.ofNat out) sz).growForWrite s.memCfg
              (UInt64.ofNat out) sz).setBytes l.region
              ((data.extract offset (offset + sz)).copySlice 0
                (((s.vm.mem.growForWrite s.memCfg (UInt64.ofNat out) sz).growForWrite s.memCfg
                  (UInt64.ofNat out) sz).bytes l.region) l.off
                (data.extract offset (offset + sz)).size))).setReg 0 0 := by
  unfold Sys.getSysvar
  refine Post.bind ?_
  unfold Sys.sysvarOut
  refine Post.bind (Post.of_charge fun cu => ?_)
  refine Post.bind (Post.of_getCtx ?_)
  refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
  refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
  rw [translateMut_slice out sz hsz]
  refine Post.bind ?_
  refine Post.bind (Post.of_touchSt ?_)
  refine Post.bind (Post.of_sliceSt hsz fun l hl => ?_)
  refine Post.pure ?_
  refine Post.pure ?_
  refine Post.bind (Post.of_ld fun idLoc hid => ?_)
  refine Post.bind (Post.of_readBytes ?_)
  refine Post.ite (fun _ => Post.bind Post.throw) (fun _ => ?_)
  refine Post.bind (Post.of_getCtx ?_)
  show Post (match s.ctx.sysvars.byId _ with | none => _ | some data => _) _ _
  split
  · rename_i hn
    refine Post.of_setR0 ⟨rfl, l, idLoc, hl, hid, ?_⟩
    split
    · rfl
    · rename_i d hd'
      exact absurd (hn.symm.trans hd') (by simp)
  · rename_i data hd
    refine Post.ite (fun hbig => ?_) (fun hfit => ?_)
    · refine Post.of_setR0 ⟨rfl, l, idLoc, hl, hid, ?_⟩
      split
      · rename_i hn'
        exact absurd (hd.symm.trans hn') (by simp)
      · rename_i d hd'
        obtain rfl : data = d := Option.some.inj (hd.symm.trans hd')
        rw [ite_eq_left hbig]
        rfl
    · refine Post.bind ?_
      show Post (Sys.writeSlice (some l) _) _ _
      unfold Sys.writeSlice
      refine Post.of_writeBytes ?_
      refine Post.of_setR0 ⟨rfl, l, idLoc, hl, hid, ?_⟩
      split
      · rename_i hn'
        exact absurd (hd.symm.trans hn') (by simp)
      · rename_i d hd'
        obtain rfl : data = d := Option.some.inj (hd.symm.trans hd')
        rw [ite_eq_right hfit]
        rfl

/-- The specification's `sol_get_sysvar`, where it succeeds with a length
that is not 0, does what `GetSysvar` says, and leaves the context as it
was. -/
theorem getSysvar_within (st : SysState) (hok : (Sys.invoke Sys.getSysvar st).1 = .ok ())
    (hsz : (st.vm.getReg 4).toNat ≠ 0) :
    (Sys.invoke Sys.getSysvar st).2.ctx = st.ctx ∧
      GetSysvar ⟨st.ctx.sysvars, st.memCfg⟩ st.vm.toMachine
        (Sys.invoke Sys.getSysvar st).2.vm.toMachine := by
  have e : (Sys.getSysvar (st.vm.getReg 1).toNat (st.vm.getReg 2).toNat (st.vm.getReg 3).toNat
      (st.vm.getReg 4).toNat (st.vm.getReg 5).toNat).run.run st =
      (.ok (), (Sys.invoke Sys.getSysvar st).2) :=
    Prod.ext hok rfl
  exact getSysvar_post _ _ _ _ _ st hsz () _ e

end Sys

/-! ## From a key to its handler

The registered syscalls depend on the feature set, but the six that `Sys`
says something about are registered before the first that does. -/

/-- The names registered before the first one that depends on a feature. -/
def firstSyscalls : List String :=
  ["abort", "sol_panic_", "sol_alloc_free_", "sol_log_", "sol_log_64_", "sol_log_compute_units_",
    "sol_log_pubkey", "sol_create_program_address", "sol_try_find_program_address", "sol_sha256",
    "sol_keccak256", "sol_secp256k1_recover"]

theorem registered_eq (f : FeatureSet) :
    ∃ rest, registeredSyscalls f false = firstSyscalls ++ rest := by
  unfold registeredSyscalls firstSyscalls
  simp only [Bool.false_eq_true, ite_false, List.append_assoc]
  exact ⟨_, rfl⟩

theorem syscallByKey_first (f : FeatureSet) (key : UInt32) (name : String)
    (h : firstSyscalls.find? (symbolKey · == key) = some name) :
    syscallByKey f false key = some name := by
  obtain ⟨rest, hr⟩ := registered_eq f
  unfold syscallByKey
  rw [hr, List.find?_append, h]
  rfl

/-- `sol_memset_` is registered whatever features are active. -/
theorem syscallByKey_memset (f : FeatureSet) :
    syscallByKey f false (UInt32.ofNat memsetKey.toNat) = some "sol_memset_" := by
  unfold syscallByKey registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-- `sol_set_return_data` is registered whatever features are active. -/
theorem syscallByKey_setReturnData (f : FeatureSet) :
    syscallByKey f false (0xa226d3eb) = some "sol_set_return_data" := by
  unfold syscallByKey registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-- A syscall that keeps the frame, called on the argument registers. -/
theorem frames_invoke {sc : Syscall} (h : ∀ a b c d e, Sys.Frames (sc a b c d e))
    (st : SysState) :
    (∃ v, (Sys.invoke sc st).2.vm.toMachine = st.vm.toMachine.setReg 0 v) ∧
      (Sys.invoke sc st).2.ctx.sysvars = st.ctx.sysvars :=
  h _ _ _ _ _ st

/-- A syscall that does not succeed, called on the argument registers. -/
theorem neverOk_invoke {sc : Syscall} (h : ∀ a b c d e, Sys.NeverOk (sc a b c d e))
    (st : SysState) : ∃ e, (Sys.invoke sc st).1 = .error e :=
  h _ _ _ _ _ st

/-- What the executor's handler returns for a key that names `sc`. -/
theorem syscallHandler_ok' {f : FeatureSet} {memCfg : MemCfg} {invoke : Invoker} {key : U32}
    {name : String} {sc : Syscall}
    (hn : syscallByKey f false (UInt32.ofNat key.toNat) = some name)
    (ht : Sys.byName? invoke name = some sc) {s s' : VmState} {env env' : InvokeCtx}
    (h : syscallHandler f memCfg invoke key s env = .ok s' env') :
    (Sys.invoke sc { vm := s, ctx := env, memCfg }).1 = .ok () ∧
      s' = (Sys.invoke sc { vm := s, ctx := env, memCfg }).2.vm ∧
      env' = (Sys.invoke sc { vm := s, ctx := env, memCfg }).2.ctx := by
  unfold syscallHandler at h
  rw [hn] at h
  simp only [ht] at h
  generalize Sys.invoke sc { vm := s, ctx := env, memCfg } = r at h ⊢
  obtain ⟨res, st⟩ := r
  cases res with
  | error e => cases e <;> cases h
  | ok u =>
    cases h
    exact ⟨rfl, rfl, rfl⟩

/-- The same, for one of the names registered first. -/
theorem syscallHandler_ok {f : FeatureSet} {memCfg : MemCfg} {invoke : Invoker} {key : U32}
    {name : String} {sc : Syscall}
    (hn : firstSyscalls.find? (symbolKey · == UInt32.ofNat key.toNat) = some name)
    (ht : Sys.byName? invoke name = some sc) {s s' : VmState} {env env' : InvokeCtx}
    (h : syscallHandler f memCfg invoke key s env = .ok s' env') :
    (Sys.invoke sc { vm := s, ctx := env, memCfg }).1 = .ok () ∧
      s' = (Sys.invoke sc { vm := s, ctx := env, memCfg }).2.vm ∧
      env' = (Sys.invoke sc { vm := s, ctx := env, memCfg }).2.ctx := by
  unfold syscallHandler at h
  rw [syscallByKey_first f _ _ hn] at h
  simp only [ht] at h
  generalize Sys.invoke sc { vm := s, ctx := env, memCfg } = r at h ⊢
  obtain ⟨res, st⟩ := r
  cases res with
  | error e => cases e <;> cases h
  | ok u =>
    cases h
    exact ⟨rfl, rfl, rfl⟩

/-- The key of `sol_get_sysvar` names that syscall, if it names any (it is
registered only with its feature). -/
theorem syscallByKey_getSysvar (f : FeatureSet) :
    syscallByKey f false (UInt32.ofNat getSysvarKey.toNat) = none ∨
      syscallByKey f false (UInt32.ofNat getSysvarKey.toNat) = some "sol_get_sysvar" := by
  unfold syscallByKey registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-- What the executor's handler returns for the key of `sol_get_sysvar`. -/
theorem syscallHandler_getSysvar {f : FeatureSet} {memCfg : MemCfg} {invoke : Invoker}
    {s s' : VmState} {env env' : InvokeCtx}
    (h : syscallHandler f memCfg invoke getSysvarKey s env = .ok s' env') :
    (Sys.invoke Sys.getSysvar { vm := s, ctx := env, memCfg }).1 = .ok () ∧
      s' = (Sys.invoke Sys.getSysvar { vm := s, ctx := env, memCfg }).2.vm ∧
      env' = (Sys.invoke Sys.getSysvar { vm := s, ctx := env, memCfg }).2.ctx := by
  rcases syscallByKey_getSysvar f with hn | hn
  · unfold syscallHandler at h
    rw [hn] at h
    cases h
  · exact syscallHandler_ok' hn rfl h

theorem name_abort :
    firstSyscalls.find? (symbolKey · == 0xb6fc1a11) = some "abort" := by
  decide +kernel
theorem name_panic :
    firstSyscalls.find? (symbolKey · == 0x686093bb) = some "sol_panic_" := by
  decide +kernel
theorem name_log :
    firstSyscalls.find? (symbolKey · == 0x207559bd) = some "sol_log_" := by
  decide +kernel
theorem name_log64 :
    firstSyscalls.find? (symbolKey · == 0x5c2a3178) = some "sol_log_64_" := by
  decide +kernel
theorem name_logComputeUnits :
    firstSyscalls.find? (symbolKey · == 0x52ba5096) =
      some "sol_log_compute_units_" := by
  decide +kernel
theorem name_logPubkey :
    firstSyscalls.find? (symbolKey · == 0x7ef088ca) =
      some "sol_log_pubkey" := by
  decide +kernel

/-- The environment a context of the executor stands for. -/
def envOf (memCfg : MemCfg) (ctx : InvokeCtx) : SysEnv := ⟨ctx.sysvars, memCfg⟩

/-- The handler the executor runs programs with does no more than `Sys`
allows, whatever features are active. -/
theorem syscallHandler_within (f : FeatureSet) (memCfg : MemCfg) (invoke : Invoker) :
    (syscallHandler f memCfg invoke).Within (envOf memCfg) := by
  intro key s env s' env' h
  unfold Sys
  have quiet {sc : Syscall} (hf : ∀ a b c d e, Sys.Frames (sc a b c d e))
      (h : s' = (Sys.invoke sc { vm := s, ctx := env, memCfg }).2.vm ∧
        env' = (Sys.invoke sc { vm := s, ctx := env, memCfg }).2.ctx) :
      envOf memCfg env' = envOf memCfg env ∧ ∃ v, s'.toMachine = s.toMachine.setReg 0 v := by
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hv, hc⟩ := frames_invoke hf { vm := s, ctx := env, memCfg }
    exact ⟨by unfold envOf; rw [hc], hv⟩
  by_cases hq : key ∈ quietSyscalls
  · rw [ite_eq_left hq]
    have hk : key = 0x207559bd ∨ key = 0x5c2a3178 ∨ key = 0x52ba5096 ∨
        key = 0x7ef088ca ∨ key = 0xa226d3eb := by
      simpa [quietSyscalls] using hq
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact quiet Sys.Frames.log (syscallHandler_ok (key := 0x207559bd) (name := "sol_log_") (sc := Sys.log) name_log rfl h).2
    · exact quiet Sys.Frames.log64 (syscallHandler_ok (key := 0x5c2a3178) (name := "sol_log_64_") (sc := Sys.log64) name_log64 rfl h).2
    · exact quiet Sys.Frames.logComputeUnits
        (syscallHandler_ok (key := 0x52ba5096) (name := "sol_log_compute_units_") (sc := Sys.logComputeUnits) name_logComputeUnits rfl h).2
    · exact quiet Sys.Frames.logPubkey
        (syscallHandler_ok (key := 0x7ef088ca) (name := "sol_log_pubkey") (sc := Sys.logPubkey) name_logPubkey rfl h).2
    · exact quiet Sys.Frames.setReturnData
        (syscallHandler_ok' (key := 0xa226d3eb) (name := "sol_set_return_data") (sc := Sys.setReturnData) (syscallByKey_setReturnData f) rfl h).2
  · rw [ite_eq_right hq]
    by_cases ha : key ∈ abortSyscalls
    · rw [ite_eq_left ha]
      have hk : key = 0xb6fc1a11 ∨ key = 0x686093bb := by simpa [abortSyscalls] using ha
      rcases hk with rfl | rfl
      · obtain ⟨hok, _⟩ := syscallHandler_ok (key := 0xb6fc1a11) (name := "abort") (sc := Sys.abort) name_abort rfl h
        obtain ⟨e, he⟩ := neverOk_invoke Sys.NeverOk.abort { vm := s, ctx := env, memCfg }
        rw [he] at hok
        cases hok
      · obtain ⟨hok, _⟩ := syscallHandler_ok (key := 0x686093bb) (name := "sol_panic_") (sc := Sys.panic) name_panic rfl h
        obtain ⟨e, he⟩ := neverOk_invoke Sys.NeverOk.panic { vm := s, ctx := env, memCfg }
        rw [he] at hok
        cases hok
    · rw [ite_eq_right ha]
      by_cases hm : key = memsetKey
      · rw [ite_eq_left hm]
        subst hm
        obtain ⟨hok, rfl, rfl⟩ :=
          syscallHandler_ok' (sc := Sys.memset) (syscallByKey_memset f) rfl h
        obtain ⟨hc, hm⟩ := Sys.memset_within _ hok
        exact ⟨by unfold envOf; rw [hc], hm⟩
      · rw [ite_eq_right hm]
        by_cases hg : key = getSysvarKey
        · rw [ite_eq_left hg]
          subst hg
          intro hsz
          obtain ⟨hok, rfl, rfl⟩ := syscallHandler_getSysvar h
          obtain ⟨hc, hm⟩ := Sys.getSysvar_within _ hok hsz
          exact ⟨by unfold envOf; rw [hc], hm⟩
        · rw [ite_eq_right hg]
          trivial

end Svm
