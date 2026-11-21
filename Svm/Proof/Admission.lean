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

private theorem admissionKeys_facts {bank : Bank} {tx : Txn} {keys : Array Pubkey}
    (h : tx.admissionKeys bank = .ok keys) :
    (∃ lookedUp, keys = tx.staticKeys ++ lookedUp) ∧ keys.size ≤ maxTxnAccounts ∧ keys.toList.Nodup := by
  unfold Txn.admissionKeys at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i lookedUp _
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hdup
  cases h
  exact ⟨⟨lookedUp, rfl⟩, Nat.le_of_not_gt (by assumption), nodup_of_no_later_dup hdup⟩

private theorem passedCheck {step : Except ε α} {reject : ε → ε'} {next : α → Except ε' β} {y : β}
    (h : (step.mapError reject >>= next) = .ok y) : ∃ x, step = .ok x ∧ next x = .ok y := by
  cases step with
  | error e => contradiction
  | ok x => exact ⟨x, rfl, h⟩

theorem admitTxn_facts {bank : Bank} {tx : Txn} {a : Admitted} (h : admitTxn bank tx = .ok a) :
    a.Facts bank tx := by
  unfold admitTxn at h
  simp only [] at h
  split at h <;> try contradiction
  obtain ⟨pending, _, h⟩ := passedCheck h
  split at h <;> try contradiction
  obtain ⟨keys, hk, h⟩ := passedCheck h
  obtain ⟨budget, _, h⟩ := passedCheck h
  obtain ⟨nonce, hage, h⟩ := passedCheck h
  cases h
  obtain ⟨layout, size, nodup⟩ := admissionKeys_facts hk
  exact ⟨layout, size, nodup, rfl, rfl, hage, rfl⟩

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

end Svm
