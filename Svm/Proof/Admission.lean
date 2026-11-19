import Svm.Spec.Txn.Execute
import Svm.Proof.Lib.Array

/-!
# What admission establishes

`admitTxn_facts`: when `admitTxn` admits a transaction, the result has the
transaction's keys without duplicates, the bank's accounts under them, the
writability after demotion, the nonce found by the age check, and a base
outcome that records them.  Proofs about a transaction start from these
facts, by name (`(admitTxn_facts ha).nodup`, ...).
-/

namespace Svm

/-- What `admitTxn` establishes about a transaction it admits as `a`. -/
structure Admitted.Facts (bank : Bank) (tx : Txn) (a : Admitted) : Prop where
  /-- The keys: the static ones, then those loaded from lookup tables. -/
  keys : ∃ lookedUp, a.keys = tx.staticKeys ++ lookedUp
  /-- Admission enforces the transaction account-lock limit. -/
  size : a.keys.size ≤ maxTxnAccounts
  /-- No key appears twice (`AccountLoadedTwice` otherwise). -/
  nodup : a.keys.toList.Nodup
  /-- The accounts before execution: the bank's, empty where it has none. -/
  before : a.before = a.keys.map (fun k => (bank.account k).getD emptyAccount)
  /-- Writability, after the demotion of reserved keys and program ids. -/
  writable : a.writable = (Array.range a.keys.size).map (tx.isWritable a.keys)
  /-- The nonce is what the age check found; `none` for a recent blockhash. -/
  age : checkAge bank tx a.keys a.writable a.before = .ok a.nonce
  /-- The outcome so far: rejected, with the keys, accounts and budget. -/
  base : a.base = { stage := .rejected, keys := a.keys, writable := a.writable, before := a.before
                    budget := a.budget, computeUnitsLeft := a.budget.unitLimit }

theorem admitTxn_facts {bank : Bank} {tx : Txn} {a : Admitted} (h : admitTxn bank tx = .ok a) :
    a.Facts bank tx := by
  unfold admitTxn at h
  simp only [] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i lookedUp _
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hdup
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i nonce hage
  simp only [Except.ok.injEq] at h
  subst h
  exact ⟨⟨lookedUp, rfl⟩, Nat.le_of_not_gt (by assumption), nodup_of_no_later_dup hdup, rfl, rfl, hage, rfl⟩

namespace Admitted.Facts
variable {bank : Bank} {tx : Txn} {a : Admitted}

/-- A static key is at its own index among the keys. -/
theorem key_static (f : a.Facts bank tx) {i : Nat} (hi : i < tx.staticKeys.size) :
    a.keys[i]? = tx.staticKeys[i]? := by
  obtain ⟨_, hl⟩ := f.keys
  rw [hl, Array.getElem?_append_left hi]

/-- The account before execution under a key is the bank's. -/
theorem account (f : a.Facts bank tx) {i : Nat} {k : Pubkey} (hk : a.keys[i]? = some k) :
    a.before[i]? = some ((bank.account k).getD emptyAccount) := by
  rw [f.before, Array.getElem?_map, hk]; rfl

end Admitted.Facts

theorem admitted_keys_nodup {bank : Bank} {tx : Txn} {a : Admitted} (admitted : admitTxn bank tx = .ok a) :
    a.keys.toList.Nodup :=
  (admitTxn_facts admitted).nodup

/-- `admitTxn_facts` as a tuple.  Kept for `TxnExecution.lean`; other proofs
use `admitTxn_facts`. -/
theorem admitTxn_ok {bank : Bank} {tx : Txn} {a : Admitted} (h : admitTxn bank tx = .ok a) :
    (∃ lookedUp, a.keys = tx.staticKeys ++ lookedUp) ∧
    a.before = a.keys.map (fun k => (bank.account k).getD emptyAccount) ∧
    checkAge bank tx a.keys a.writable a.before = .ok a.nonce ∧
    a.keys.toList.Nodup ∧
    a.base = { stage := .rejected, keys := a.keys, writable := a.writable, before := a.before
               budget := a.budget, computeUnitsLeft := a.budget.unitLimit } :=
  let f := admitTxn_facts h
  ⟨f.keys, f.before, f.age, f.nodup, f.base⟩

/-- `(admitTxn_facts h).writable`, kept for `TxnExecution.lean`. -/
theorem admitTxn_writable {bank : Bank} {tx : Txn} {a : Admitted} (h : admitTxn bank tx = .ok a) :
    a.writable = (Array.range a.keys.size).map (tx.isWritable a.keys) :=
  (admitTxn_facts h).writable

end Svm
