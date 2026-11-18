import Svm.Proof.Conservation

/-! The complete account stored at a named key on successful commit. Admission
gives distinct physical keys even when instruction arguments alias. -/
namespace Svm

theorem admitted_keys_nodup {bank : Bank} {tx : Txn} {a : Admitted} (admitted : admitTxn bank tx = .ok a) :
    a.keys.toList.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have bi : i < a.keys.size := hi
  have bj : j < a.keys.size := hj
  simpa only [getElem!_pos a.keys i bi, getElem!_pos a.keys j bj, Array.getElem_toList] using
    keys_distinct a.keys (admitTxn_ok admitted).2.2.2.1 lt bj

/-- Account value committed by the bank. A zero-lamport write deletes its key. -/
def Account.stored? (a : Account) : Option Account := if a.lamports = 0 then none else some a

/-- A slot's effect on its bank key, including missing and read-only slots. -/
def TxnOutcome.storedAt (o : TxnOutcome) (i : Nat) (old : Option Account) : Option Account :=
  match o.after[i]?, o.writable[i]? with
  | some a, some true => a.stored?
  | _, _ => old

namespace SlotBank

private theorem commitStep_at (o : TxnOutcome) (b : SlotBank) {i : Nat} {key : Pubkey}
    (slot : o.keys[i]? = some key) : (commitStep o b i).account key = o.storedAt i (b.account key) := by
  cases write : o.writable[i]? with
  | none => cases post : o.after[i]? <;> simp [commitStep, TxnOutcome.storedAt, slot, post, write]
  | some w =>
    cases w <;> cases post : o.after[i]? <;>
      simp [commitStep, TxnOutcome.storedAt, slot, post, write, put, Account.stored?]

private theorem commitStep_other (o : TxnOutcome) (b : SlotBank) (i : Nat) {key : Pubkey}
    (apart : o.keys[i]? ≠ some key) : (commitStep o b i).account key = b.account key := by
  unfold commitStep
  split
  · rename_i k a keyAt _ _
    exact put_account_ne _ _ _ _ (fun eq => apart (eq ▸ keyAt))
  · rfl

private theorem foldl_commit_at (o : TxnOutcome) {i : Nat} {key : Pubkey} (slot : o.keys[i]? = some key)
    (unique : o.keys.toList.Nodup) (indices : List Nat) (b : SlotBank) :
    (indices.foldl (commitStep o) b).account key =
      if i ∈ indices then o.storedAt i (b.account key) else b.account key := by
  induction indices generalizing b with
  | nil => simp
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    by_cases same : j = i
    · subst j
      rw [commitStep_at o b slot]
      simp only [List.mem_cons, true_or, ite_true]
      by_cases again : i ∈ rest
      · simp only [again, ite_true, TxnOutcome.storedAt]
        cases o.after[i]? <;> cases o.writable[i]? <;> try rfl
        rename_i flag
        cases flag <;> rfl
      · simp [again]
    · have apart : o.keys[j]? ≠ some key := by
        intro other
        have bound : j < o.keys.toList.length := (Array.getElem?_eq_some_iff.mp other).choose
        exact same ((unique.getElem?_inj bound).mp (by simpa using other.trans slot.symm))
      rw [commitStep_other o b j apart]
      simp [Ne.symm same]

/-- The value of an actual bank key in a successful transaction. Read-only
accounts retain the old bank value. The endpoint can be any transaction slot. -/
theorem commit_success_at (b : SlotBank) (tx : Txn) (o : TxnOutcome) (executed : o.stage = .executed)
    (ok : o.error = none) (unique : o.keys.toList.Nodup) {i : Nat} {key : Pubkey}
    (slot : o.keys[i]? = some key) : (b.commit tx o).account key = o.storedAt i (b.account key) := by
  have room := (Array.getElem?_eq_some_iff.mp slot).choose
  rw [commit_account_eq _ _ _ (executed ▸ (by decide : TxnStage.executed ≠ .rejected)),
    commitAccounts_success_account _ _ _ executed ok, foldl_commit_at o slot unique]
  simp [room]

end SlotBank
end Svm
