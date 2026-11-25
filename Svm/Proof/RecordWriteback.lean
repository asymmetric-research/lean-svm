import Svm.Proof.AlignedRecord
import Svm.Proof.AccountRefs
import Svm.Proof.Lib.StateLogic
import Svm.Proof.Lib.Array

/-! Reading actual accounts back from a successful aligned, copied writeback.
The physical slot and cursor come from the instruction and its original lengths.
Only the payload length, data, lamports and owner come from program output. -/

namespace Svm.AlignedOutput
open Deserialize

/-- A successful record write keeps the key table and every other account. -/
structure SlotWrite (before after : TxnCtx) (slot : Nat) (account : Account) : Prop where
  keys : after.keys = before.keys
  atSlot : after.accounts[slot]? = some account
  other : ∀ j, j ≠ slot → after.accounts[j]? = before.accounts[j]?

private theorem SlotWrite.same {t : TxnCtx} {idx : Nat} {a : Account}
    (atSlot : t.accounts[idx]? = some a) : SlotWrite t t idx a :=
  ⟨rfl, atSlot, fun _ _ => rfl⟩

private theorem SlotWrite.replace {t : TxnCtx} {idx : Nat} {old : Account}
    (atSlot : t.accounts[idx]? = some old) (a : Account) : SlotWrite t (t.setAccount idx a) idx a :=
  ⟨rfl, by rw [t.accounts_setAccount atSlot, ite_eq_left rfl],
    fun j ne => by rw [t.accounts_setAccount atSlot, ite_eq_right ne.symm]⟩

private theorem SlotWrite.thenWrite {s t u : TxnCtx} {idx : Nat} {a b : Account}
    (h : SlotWrite s t idx a) (k : SlotWrite t u idx b) : SlotWrite s u idx b :=
  ⟨k.keys.trans h.keys, k.atSlot, fun j hj => (k.other j hj).trans (h.other j hj)⟩

private theorem upd_ok {f : TxnCtx → Except InstrError TxnCtx} {t last : TxnCtx} {u : Unit}
    (h : (upd f).run t = (.ok u, last)) : f t = .ok last := by
  cases hft : f t with
  | error e =>
    have eq : (upd f).run t = (.error e, t) := by
      simp only [upd, run_bind, run_get, hft]
      rfl
    rw [eq] at h
    cases h
  | ok s =>
    have eq : (upd f).run t = (.ok (), s) := by
      simp only [upd, run_bind, run_get, hft]
      rfl
    cases eq.symm.trans h
    rfl

private theorem update_lamports {t last : TxnCtx} {instr : InstrInfo} {i : Nat}
    {arg : InstrAccount} {a : Account} {value : Nat}
    (pos : instr.accounts[i]? = some arg) (slot : t.accounts[arg.indexInTxn]? = some a)
    (ran : t.setLamports instr i value = .ok last) : SlotWrite t last arg.indexInTxn {a with lamports := value} := by
  have lookup : t.instrAcct? instr i = some (arg.indexInTxn, a) := by simp [TxnCtx.instrAcct?, pos, slot]
  rw [(TxnCtx.setLamports_ok lookup ran).2.2]
  split
  · rename_i eq
    rw [← eq]
    exact .same slot
  · exact .replace slot _

private theorem update_data {t last : TxnCtx} {instr : InstrInfo} {i : Nat}
    {arg : InstrAccount} {a : Account} {bytes : ByteArray}
    (pos : instr.accounts[i]? = some arg) (slot : t.accounts[arg.indexInTxn]? = some a)
    (ran : t.setDataFromSlice instr i bytes = .ok last) : SlotWrite t last arg.indexInTxn {a with data := bytes} := by
  have lookup : t.instrAcct? instr i = some (arg.indexInTxn, a) := by simp [TxnCtx.instrAcct?, pos, slot]
  unfold TxnCtx.setDataFromSlice at ran
  cases perm : t.canDataBeResized instr i bytes.size with
  | error e => simp [perm, bind, Except.bind] at ran
  | ok u =>
    simp only [perm, lookup, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ran
    subst last
    have write := SlotWrite.replace (t := { t with resizeDelta := t.resizeDelta + ((bytes.size : Int) - a.data.size) })
      (idx := arg.indexInTxn) (old := a) slot {a with data := bytes}
    exact ⟨write.keys, write.atSlot, write.other⟩

private theorem update_owner {t last : TxnCtx} {instr : InstrInfo} {i : Nat}
    {arg : InstrAccount} {a : Account} {key : Pubkey}
    (pos : instr.accounts[i]? = some arg) (slot : t.accounts[arg.indexInTxn]? = some a)
    (ran : t.setOwner instr i key = .ok last) : SlotWrite t last arg.indexInTxn {a with owner := key} := by
  have lookup : t.instrAcct? instr i = some (arg.indexInTxn, a) := by simp [TxnCtx.instrAcct?, pos, slot]
  unfold TxnCtx.setOwner at ran
  simp only [lookup, bind, Except.bind, pure, Except.pure] at ran
  repeat' split at ran
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq] at ran; subst last; exact .replace slot _)
    | (simp only [Except.ok.injEq] at ran; subst last; rename_i eq; rw [← eq]; exact .same slot)

private theorem after_read {instr : InstrInfo} {i idx : Nat} {a : Account} {t last : TxnCtx}
    {k : Account → M α} {v : α} (look : t.instrAcct? instr i = some (idx, a))
    (ran : Runs (acctOf instr i >>= k) t v last) : Runs (k a) t v last := by
  simpa only [Runs, run_bind, run_acct look] using ran

private theorem after_get {t last : TxnCtx} {k : TxnCtx → M α} {v : α}
    (ran : Runs (get >>= k) t v last) : Runs (k t) t v last := by
  simpa only [Runs, run_bind, run_get] using ran

private theorem after_guard {bad : Prop} [Decidable bad] {e : InstrError} {k : β → M α}
    {rest : M α} {t last : TxnCtx} {v : α}
    (ran : Runs (if bad then (throw e >>= k) else rest) t v last) :
    ¬ bad ∧ Runs rest t v last := by
  by_cases h : bad
  · simp only [h, ite_true, Runs, run_bind] at ran
    cases ran
  · exact ⟨h, by simpa only [h, ite_false] using ran⟩

private theorem after_update {f : TxnCtx → Except InstrError TxnCtx} {k : Unit → M α}
    {t last : TxnCtx} {v : α} (ran : Runs (upd f >>= k) t v last) :
    ∃ mid, f t = .ok mid ∧ Runs (k ()) mid v last := by
  obtain ⟨u, mid, wrote, rest⟩ := Wp.bind_eq_ok ran
  cases u
  exact ⟨mid, upd_ok wrote, rest⟩

private theorem optional_update {c : Prop} [Decidable c] {f : TxnCtx → Except InstrError TxnCtx}
    {k : Unit → M α} {t last : TxnCtx} {v : α} (P : TxnCtx → Prop)
    (ran : Runs (if c then upd f >>= k else k ()) t v last)
    (write : ∀ mid, f t = .ok mid → P mid) (skip : ¬c → P t) :
    ∃ mid, P mid ∧ Runs (k ()) mid v last := by
  by_cases h : c
  · rw [ite_eq_left h] at ran
    obtain ⟨mid, ok, rest⟩ := after_update ran
    exact ⟨mid, write mid ok, rest⟩
  · exact ⟨t, skip h, by simpa only [h, ite_false] using ran⟩

/-- The account read from a full aligned record. The executable flag is kept
from the original account. A successful loader checks the payload fits even
when the program changed its length. -/
structure RecordResult (buf : ByteArray) (start : Nat) (before after : Account) : Prop where
  owner : Pubkey.ofBytes? (buf.extract (start+40) (start+72)) = some after.owner
  lamports : after.lamports = u64At buf (start+72)
  length : after.data.size = u64At buf (start+80)
  data : after.data = payload buf start (u64At buf (start+80))
  executable : after.executable = before.executable

private theorem lookup_of_slot {t : TxnCtx} {instr : InstrInfo} {i : Nat} {arg : InstrAccount} {a : Account}
    (pos : instr.accounts[i]? = some arg) (slot : t.accounts[arg.indexInTxn]? = some a) :
    t.instrAcct? instr i = some (arg.indexInTxn, a) := by simp [TxnCtx.instrAcct?, pos, slot]

/-- Invert a successful fresh record, including a change to its length, owner
or lamports. No assumptions about write permission or the output bytes are
required: every runtime check on this path actually succeeded. -/
theorem fresh_result {cfg : SerializeCfg} (flat : cfg.vasAdjust = false) {instr : InstrInfo}
    {i start : Nat} {seen : Array Nat} {pre : Array Nat} {buf : ByteArray} {t last : TxnCtx}
    {arg : InstrAccount} {a : Account} {r : ForInStep (Nat × Array Nat)}
    (pos : instr.accounts[i]? = some arg) (slot : t.accounts[arg.indexInTxn]? = some a)
    (first : seen.contains arg.indexInTxn = false)
    (ran : Runs (abiV1Step cfg instr pre buf i (start, seen)) t r last) :
    r = .yield (AlignedInput.nextRecord start pre[i]!, seen.push arg.indexInTxn) ∧
    ∃ b, SlotWrite t last arg.indexInTxn b ∧ RecordResult buf start a b := by
  have bang := getBang_of_getElem? pos
  simp only [abiV1Step, getD_default, getD_zero, bang, first, flat, Bool.false_eq_true, Bool.false_and, Bool.not_false,
    ite_false, ite_true] at ran
  let coins := u64At buf (start+72)
  let len := u64At buf (start+80)
  let bytes := payload buf start len
  have h := after_read (lookup_of_slot pos slot) ran
  obtain ⟨t₁, w₁, next⟩ := optional_update (SlotWrite t · arg.indexInTxn {a with lamports := coins}) h
    (fun _ ok => update_lamports pos slot ok) (fun keep => by
      change ¬(coins ≠ a.lamports) at keep
      rw [Classical.byContradiction keep]
      exact .same slot)
  obtain ⟨_, next⟩ := after_guard next
  have h₁ := after_read (lookup_of_slot pos w₁.atSlot) next
  obtain ⟨fits, next⟩ := after_guard h₁
  have h₂ := after_get next
  have fits : start + 88 + len ≤ buf.size := Nat.le_of_not_gt fits
  have length : bytes.size = len := by simp [bytes, payload, Nat.min_eq_left fits]
  let paid := {a with lamports := coins}
  let filled := {paid with data := bytes}
  have dataStage {k : Unit → M (ForInStep (Nat × Array Nat))}
      (hdata : Runs (match t₁.canDataBeResized instr i len with
        | .ok _ => upd (·.setDataFromSlice instr i bytes) >>= k
        | .error e => if paid.data.size ≠ len ∨ paid.data ≠ bytes then (throw e >>= k) else k ()) t₁ r last) :
      ∃ t₂, SlotWrite t t₂ arg.indexInTxn filled ∧ Runs (k ()) t₂ r last := by
    cases perm : t₁.canDataBeResized instr i len with
    | ok u =>
      rw [perm] at hdata
      obtain ⟨mid, ok, rest⟩ := after_update hdata
      exact ⟨mid, w₁.thenWrite (update_data pos w₁.atSlot ok), rest⟩
    | error e =>
      rw [perm] at hdata
      obtain ⟨same, rest⟩ := after_guard hdata
      have eq : paid.data = bytes := Classical.byContradiction fun ne => same (.inr ne)
      refine ⟨t₁, ?_, rest⟩
      simpa only [filled, ← eq] using w₁
  obtain ⟨t₂, w₂, next⟩ := dataStage h₂
  cases owner : Pubkey.ofBytes? (buf.extract (start+40) (start+72)) with
  | none =>
    rw [show Pubkey.ofBytes? (buf.extract (start+40) (start+40+32)) = none from owner] at next
    cases next
  | some key =>
    rw [show Pubkey.ofBytes? (buf.extract (start+40) (start+40+32)) = some key from owner] at next
    have h₃ := after_read (lookup_of_slot pos w₂.atSlot) next
    obtain ⟨t₃, w₃, done⟩ := optional_update (SlotWrite t₂ · arg.indexInTxn {filled with owner := key}) h₃
      (fun _ ok => update_owner pos w₂.atSlot ok) (fun keep => by
        change ¬(filled.owner ≠ key) at keep
        rw [← Classical.byContradiction keep]
        exact .same w₂.atSlot)
    rw [Runs, run_pure] at done
    obtain ⟨hr, hs⟩ := Prod.mk.inj done
    replace hr := Except.ok.inj hr
    subst r last
    refine ⟨?_, _, w₂.thenWrite w₃, owner, rfl, length, rfl, rfl⟩
    apply congrArg (fun n => ForInStep.yield (n, seen.push arg.indexInTxn))
    change start+88 + (maxPermittedDataIncrease + pre[i]! + _) + 8 = _
    unfold AlignedInput.nextRecord
    ac_rfl

end Svm.AlignedOutput
