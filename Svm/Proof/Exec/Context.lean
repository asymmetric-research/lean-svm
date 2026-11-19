import Svm.Proof.Exec.Derive
import Svm.Spec.Runtime.AccountRegions
import Svm.Proof.AlignedOutput
import Svm.Proof.Invocation

/-!
# The account operations keep account-table properties

Every operation on a transaction context below the programs keeps every
`CtxInv` property (`Svm/Proof/Exec/Rules.lean`): the account operations,
whose checks show that their stores are allowed; pushing and popping
instructions; bringing the account table up to date with memory; and
writing a program's output back (deserialization).
-/

namespace Svm
namespace TxnCtx
variable {W : StoreRule} {P : TxnCtx → Prop}

section
set_option linter.unusedSimpArgs false

theorem setLamports_keep (hP : CtxInv W P) {t t' : TxnCtx} {instr : InstrInfo} (htop : InstrOnTop P instr) {i l : Nat}
    (h : P t) (he : t.setLamports instr i l = .ok t') : P t' := by
  obtain ⟨idx, a, ha, _⟩ := setLamports_frame he
  obtain ⟨hown, _, heq⟩ := setLamports_ok ha he
  rw [heq]
  split
  · exact h
  · refine hP.store_sameData ?_ (fun cur hc => by rw [instrAcct_acc ha] at hc; cases hc; rfl) h
    by_cases hlt : l < a.lamports
    · exact AllowedStore.of_owned _ (htop t h) (hown hlt) ha (Or.inl rfl)
    · intro cur hcur
      rw [instrAcct_acc ha] at hcur
      cases hcur
      exact Or.inl ⟨rfl, rfl, Nat.le_of_not_lt hlt⟩

theorem canDataBeResized_owned {t : TxnCtx} {instr : InstrInfo} {i n : Nat}
    (hr : t.canDataBeResized instr i n = .ok ()) : t.isOwnedByCurrentProgram instr i = true := by
  unfold canDataBeResized at hr
  cases ha : t.instrAcct? instr i with
  | none => simp [ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hr
  | some p =>
    simp only [ha, bind, Except.bind, pure, Except.pure] at hr
    repeat' split at hr
    all_goals first
      | (simp [throw, throwThe, MonadExceptOf.throw] at hr; done)
      | exact (canDataBeChanged_ok hr).2

theorem setDataFromSlice_keep (hP : CtxInv W P) {t t' : TxnCtx} {instr : InstrInfo} (htop : InstrOnTop P instr)
    (hns : NotSystem P) {i : Nat}
    {data : ByteArray} (h : P t) (he : t.setDataFromSlice instr i data = .ok t') : P t' := by
  unfold setDataFromSlice at he
  cases hr : t.canDataBeResized instr i data.size with
  | error e => simp [hr, bind, Except.bind] at he
  | ok u =>
    cases ha : t.instrAcct? instr i with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at he
    | some p =>
      simp only [hr, ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
      subst he
      exact hP.store_notSystem hns (AllowedStore.of_owned (t := t) _ (htop t h) (canDataBeResized_owned hr) ha
          (Or.inl rfl))
        (hP.frame t _ rfl rfl rfl h)

theorem setDataLength_keep (hP : CtxInv W P) {t t' : TxnCtx} {instr : InstrInfo} (htop : InstrOnTop P instr)
    (hns : NotSystem P) {i n : Nat}
    (h : P t) (he : t.setDataLength instr i n = .ok t') : P t' := by
  unfold setDataLength at he
  cases hr : t.canDataBeResized instr i n with
  | error e => simp [hr, bind, Except.bind] at he
  | ok u =>
    cases ha : t.instrAcct? instr i with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at he
    | some p =>
      simp only [hr, ha, bind, Except.bind, pure, Except.pure] at he
      split at he
      · simp only [Except.ok.injEq] at he; subst he; exact h
      · simp only [Except.ok.injEq] at he; subst he
        exact hP.store_notSystem hns (AllowedStore.of_owned (t := t) _ (htop t h) (canDataBeResized_owned hr) ha
          (Or.inl rfl))
          (hP.frame t _ rfl rfl rfl h)

theorem setOwner_keep (hP : CtxInv W P) {t t' : TxnCtx} {instr : InstrInfo} (htop : InstrOnTop P instr) {i : Nat} {owner : Pubkey}
    (h : P t) (he : t.setOwner instr i owner = .ok t') : P t' := by
  cases ha : t.instrAcct? instr i with
  | none => simp [setOwner, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at he
  | some p =>
    obtain ⟨idx, a⟩ := p
    have hown := (setOwner_ok ha he).1
    have hzero := (setOwner_ok ha he).2.2
    have hsame : ∀ cur, t.accounts[idx]? = some cur → a.data = cur.data := by
      intro cur hc; rw [instrAcct_acc ha] at hc; cases hc; rfl
    unfold setOwner at he
    simp only [ha, bind, Except.bind, pure, Except.pure] at he
    repeat' split at he
    all_goals first
      | (simp [throw, throwThe, MonadExceptOf.throw] at he; done)
      | (simp only [Except.ok.injEq] at he; subst he
         first | exact h | exact hP.store_sameData (AllowedStore.of_owned _ (htop t h) hown ha (Or.inr ⟨rfl, hzero⟩)) hsame h)

theorem markCurrentInstr_keep (hP : CtxInv W P) {t : TxnCtx} (idx : Nat) (h : P t) :
    P (t.markCurrentInstr idx) := by
  unfold markCurrentInstr
  split
  · exact h
  · rename_i i hi
    have hkey : t.keys[i]? = some Pubkey.sysvarInstructions := by
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [decide_eq_true_eq] at hp
      rw [Array.getElem?_eq_getElem hlt, hp]
    repeat' split
    all_goals first
      | exact h
      | exact hP.store_sysvar hkey h

/-- Marking the current instruction writes the instructions sysvar only. -/
theorem markCurrentInstr_get_ne (t : TxnCtx) (idx j : Nat)
    (hj : t.keys[j]? ≠ some Pubkey.sysvarInstructions) :
    (t.markCurrentInstr idx).accounts[j]? = t.accounts[j]? := by
  unfold markCurrentInstr
  split
  · rfl
  · rename_i i hi
    have hkey : t.keys[i]? = some Pubkey.sysvarInstructions := by
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [decide_eq_true_eq] at hp
      rw [Array.getElem?_eq_getElem hlt, hp]
    have hne : j ≠ i := fun e => hj (e ▸ hkey)
    repeat' split
    all_goals first
      | rfl
      | exact setAccount_get_ne t _ hne

theorem markCurrentInstr_keys (t : TxnCtx) (idx : Nat) : (t.markCurrentInstr idx).keys = t.keys := by
  unfold markCurrentInstr
  repeat' split
  all_goals rfl

theorem pop_accounts (t : TxnCtx) : t.pop.1.accounts = t.accounts := by
  unfold pop
  split <;> rfl

/-- What a successful push does: a frame for the instruction on the stack,
and the index of the current instruction in the instructions sysvar. -/
theorem push_ok {t t' : TxnCtx} {instr : InstrInfo} (he : t.push instr = .ok t') :
    t' = ({ t with stack := { instr, startLamports := t.instrLamports instr } :: t.stack }
            ).markCurrentInstr t.currentIdx := by
  unfold push at he
  simp only [bind, Except.bind, pure, Except.pure] at he
  repeat' split at he
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at he; done)
    | (simp only [Except.ok.injEq] at he; exact he.symm)

end

theorem beginTopLevel_keep (hP : CtxInv W P) {t : TxnCtx} (instr : InstrInfo) (index : Nat) (h : P t) :
    P (t.beginTopLevel instr index) :=
  hP.frame t _ rfl rfl rfl h

end TxnCtx

variable {W : StoreRule} {P : TxnCtx → Prop}

/-- Bringing the account table up to date with memory keeps `P`: without
account regions (the layout when `virtual_address_space_adjustments` is
off) it stores nothing; otherwise `P` must survive any store, because what
it stores comes from the VM's memory. -/
theorem pullAccounts_keep (hP : CtxInv W P) (regions : Array RegionDesc) (instr : InstrInfo)
    {t : TxnCtx} (mem : Memory) (hreg : (∀ d ∈ regions, d.account = none) ∨ AnyStore P) (h : P t) :
    P (pullAccounts regions instr t mem) := by
  unfold pullAccounts
  apply Array.foldl_induction (motive := fun _ t => P t)
  · exact hP.frame t _ rfl rfl rfl h
  · intro i t ht
    rcases hreg with hreg | hfree
    · have hd : ((regions.zip mem.input)[i]).1.account = none := by
        apply hreg
        have := Array.getElem_mem i.isLt
        exact (Array.of_mem_zip this).1
      simp only [hd, Option.bind_none]
      exact ht
    · repeat' split
      all_goals first | exact ht | exact hfree _ _ _ ht

namespace Deserialize

theorem upd_inv {f : TxnCtx → Except InstrError TxnCtx}
    (h : ∀ t t', P t → f t = .ok t' → P t') : Keeps P (upd f) := by
  unfold upd
  apply Inv.bind_get
  intro s hs
  split
  · rename_i t ht; exact Inv.set (h s t hs ht)
  · exact Inv.throw _

@[inv] theorem upd_setLamports_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i l : Nat) :
    Keeps P (upd (·.setLamports instr i l)) :=
  upd_inv fun _ _ h he => TxnCtx.setLamports_keep hP htop.onTop h he

@[inv] theorem upd_setDataFromSlice_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i : Nat) (d : ByteArray) :
    Keeps P (upd (·.setDataFromSlice instr i d)) :=
  upd_inv fun _ _ h he => TxnCtx.setDataFromSlice_keep hP htop.onTop htop.notSystem h he

@[inv] theorem upd_setDataLength_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i n : Nat) :
    Keeps P (upd (·.setDataLength instr i n)) :=
  upd_inv fun _ _ h he => TxnCtx.setDataLength_keep hP htop.onTop htop.notSystem h he

@[inv] theorem upd_setOwner_inv (hP : CtxInv W P) (instr : InstrInfo) (htop : Running P instr) (i : Nat) (o : Pubkey) :
    Keeps P (upd (·.setOwner instr i o)) :=
  upd_inv fun _ _ h he => TxnCtx.setOwner_keep hP htop.onTop h he

derive_inv acctOf
derive_inv abiV1
derive_inv abiV0

end Deserialize

/-- Writing a program's output back keeps `P`. -/
theorem deserializeParameters_keep (hP : CtxInv W P) (cfg : SerializeCfg) {t : TxnCtx}
    (instr : InstrInfo) (htop : Running P instr) (isDeprecated : Bool) (preLens : Array Nat)
    (buf : ByteArray) (h : P t) :
    P (deserializeParameters cfg t instr isDeprecated preLens buf).2 := by
  unfold deserializeParameters
  split
  · exact (Deserialize.abiV0_inv hP cfg instr preLens buf htop).keep t h
  · exact (Deserialize.abiV1_inv hP cfg instr preLens buf htop).keep t h

end Svm
