import Svm.Spec.Block
import Svm.Proof.Lib.Array

/-!
# What committing a transaction stores

`SlotBank.commit` stores a transaction's outcome (`commitAccounts`) and
accounts for its cost and its status.  What it does to the accounts, by
outcome:

* a rejected transaction is not committed (`commit_rejected`); a no-op one
  changes no account (`commitAccounts_noop_account`);
* a successful one stores what execution left in its writable accounts
  (`commitStep`; `commit_success_at`, `commitAccounts_success_account`);
* a failed one stores only its fee payer and its nonce account (`rollback`;
  `commitAccounts_failed_lamports`, `commitAccounts_failed_nonce`);
* in every case an account the transaction does not name is untouched
  (`commit_account`), and so is one it names but may not write
  (`commit_unwritten`, `commit_failed_untouched`).

Storing the accounts leaves the status cache and the blockhash queue alone
(`commitAccounts_processed`, `commit_blockhashQueue`).

Together with the account locks, `commit_account` is what lets
transactions with disjoint accounts be executed in any order.
-/

namespace Svm

/-- Account value committed by the bank. A zero-lamport write deletes its key. -/
def Account.stored? (a : Account) : Option Account := if a.lamports = 0 then none else some a

/-- A slot's effect on its bank key, including missing and read-only slots. -/
def TxnOutcome.storedAt (o : TxnOutcome) (i : Nat) (old : Option Account) : Option Account :=
  match o.after[i]?, o.writable[i]? with
  | some a, some true => a.stored?
  | _, _ => old

namespace SlotBank

/-! ## Storing one account -/

theorem put_account_ne (b : SlotBank) (key k : Pubkey) (a : Account) (h : k ≠ key) :
    (b.put key a).account k = b.account k := by
  simp [put, h]

theorem put_account_self (b : SlotBank) (key : Pubkey) (a : Account) :
    ((b.put key a).account key).getD emptyAccount = emptyAccount ∨
    ((b.put key a).account key).getD emptyAccount = a := by
  by_cases h : a.lamports = 0 <;> simp [put, h]

/-! ## A successful transaction: `commitStep` -/

theorem foldl_commitStep_account (o : TxnOutcome) (k : Pubkey)
    (hk : ∀ i : Nat, o.keys[i]? = some k → o.writable[i]? ≠ some true) :
    ∀ (l : List Nat) (b : SlotBank), (l.foldl (commitStep o) b).account k = b.account k := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons i rest ih =>
    intro b
    rw [List.foldl_cons, ih]
    unfold commitStep
    split
    · rename_i key a hkey _ hw
      apply put_account_ne
      intro heq
      subst heq
      exact hk i hkey hw
    · rfl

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

theorem foldl_commitStep_at (o : TxnOutcome) {i : Nat} {key : Pubkey} (slot : o.keys[i]? = some key)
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


/-- Storing a successful transaction's accounts, in lamports: each key holds
what execution left if it is writable, and what it held otherwise. -/
theorem commitSteps_lamports (o : TxnOutcome) (hnodup : o.keys.toList.Nodup)
    (hafter : o.after.size = o.keys.size) (b : SlotBank) {j : Nat} (hj : j < o.keys.size) :
    (((List.range o.keys.size).foldl (commitStep o) b).get o.keys[j]!).lamports
      = if o.writable.getD j false = true then (o.after[j]!).lamports else (b.get o.keys[j]!).lamports := by
  have slot : o.keys[j]? = some o.keys[j]! := by simp [hj]
  have hlt : j < o.after.size := hafter ▸ hj
  unfold get
  rw [foldl_commitStep_at o slot hnodup, ite_eq_left (List.mem_range.mpr hj)]
  unfold TxnOutcome.storedAt
  rw [show o.after[j]? = some o.after[j]! by simp [hlt]]
  cases hw : o.writable[j]? with
  | none => simp [Array.getD_eq_getD_getElem?, hw]
  | some w =>
    cases w
    · simp [Array.getD_eq_getD_getElem?, hw]
    · simp only [Array.getD_eq_getD_getElem?, hw, Option.getD_some, ite_true, Account.stored?]
      split <;> simp_all [emptyAccount]
/-! ## A failed transaction: `rollback` -/

theorem rollback_account (b : SlotBank) (o : TxnOutcome) (k : Pubkey)
    (hpayer : o.keys[0]? ≠ some k)
    (hnonce : ∀ n, o.nonce = some n → o.keys[n.index]? ≠ some k) :
    (b.rollback o).account k = b.account k := by
  have nonceStep :
      (match o.nonce with
        | some n =>
          match o.keys[n.index]?, o.before[n.index]? with
          | some k, some a =>
            b.put k { a with data := n.advancedData
                             lamports := if n.index = 0 then o.feePayerLamports else a.lamports }
          | _, _ => b
        | none => b).account k = b.account k := by
    split
    · rename_i n hn
      split
      · rename_i kn an hkn _
        apply put_account_ne
        intro e
        subst e
        exact hnonce n hn hkn
      · rfl
    · rfl
  unfold rollback
  simp only []
  split
  · exact nonceStep
  · split
    · rename_i k0 a0 hk0 _
      refine (put_account_ne _ _ _ _ ?_).trans nonceStep
      intro e
      subst e
      exact hpayer hk0
    · exact nonceStep

/-! ## `commitAccounts`, by outcome -/

/-- An account the transaction does not name is the same before and after
the transaction is committed. -/
theorem commitAccounts_account (b : SlotBank) (n : Nat) (o : TxnOutcome) (k : Pubkey)
    (hk : k ∉ o.keys) : (b.commitAccounts n o).account k = b.account k := by
  have hne : ∀ (i : Nat) (key : Pubkey), o.keys[i]? = some key → k ≠ key := by
    intro i key hkey heq
    subst heq
    exact hk (Array.mem_of_getElem? hkey)
  unfold commitAccounts
  split
  · rfl
  · rfl
  all_goals
    simp only []
    split
    · exact foldl_commitStep_account o k (fun i hi _ => hk (Array.mem_of_getElem? hi)) _ b
    · exact rollback_account b o k (fun h0 => hne 0 k h0 rfl) (fun n _ hn => hne n.index k hn rfl)

/-- The accounts after committing, by outcome. -/
theorem commitAccounts_account_cases (b : SlotBank) (num : Nat) (o : TxnOutcome) :
    (b.commitAccounts num o).account =
      if o.stage = .rejected ∨ o.stage = .noop then b.account
      else if o.error.isNone then ((List.range o.keys.size).foldl (commitStep o) b).account
      else (b.rollback o).account := by
  unfold commitAccounts
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]
  all_goals
    rename_i h
    simp only [h, reduceCtorEq, or_self, ite_false]
    split <;> rfl

theorem commitAccounts_noop_account (b : SlotBank) (sigs : Nat) (o : TxnOutcome)
    (hstage : o.stage = .noop) : (b.commitAccounts sigs o).account = b.account := by
  unfold commitAccounts
  simp [hstage]

/-- The accounts after committing a successful transaction. -/
theorem commitAccounts_success_account (b : SlotBank) (sigs : Nat) (o : TxnOutcome)
    (hstage : o.stage = .executed) (herr : o.error = none) :
    (b.commitAccounts sigs o).account
      = ((List.range o.keys.size).foldl (commitStep o) b).account := by
  unfold commitAccounts
  simp only [hstage, herr, Option.isNone_none, ite_true]

/-- Committing a failed transaction that used a durable nonce leaves the
nonce account either gone or holding the advanced data. -/
theorem commitAccounts_failed_nonce (b : SlotBank) (sigs : Nat) (o : TxnOutcome) (n : NonceInfo)
    (key : Pubkey) (acct : Account)
    (hstage : o.stage = .feesOnly ∨ o.stage = .executed) (herr : o.error.isNone = false)
    (hn : o.nonce = some n) (hk : o.keys[n.index]? = some key) (hb : o.before[n.index]? = some acct)
    (h0 : n.index ≠ 0 → o.keys[0]? ≠ some key) :
    ((b.commitAccounts sigs o).account key).getD emptyAccount = emptyAccount ∨
    (((b.commitAccounts sigs o).account key).getD emptyAccount).data = n.advancedData := by
  have main : ∀ b' : SlotBank,
      ((b'.put key { acct with data := n.advancedData
                               lamports := if n.index = 0 then o.feePayerLamports else acct.lamports }).account key).getD
          emptyAccount = emptyAccount ∨
      (((b'.put key { acct with data := n.advancedData
                                lamports := if n.index = 0 then o.feePayerLamports else acct.lamports }).account key).getD
          emptyAccount).data = n.advancedData := by
    intro b'
    rcases put_account_self b' key { acct with data := n.advancedData
                                               lamports := if n.index = 0 then o.feePayerLamports else acct.lamports } with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h])
  unfold commitAccounts rollback
  rcases hstage with hs | hs <;> simp only [hs, herr, hn, hk, hb, Bool.false_eq_true, ite_false, Option.map_some,
    Option.some.injEq]
  all_goals
    by_cases hz : n.index = 0
    · simp only [hz, ite_true]
      simpa [hz] using main b
    · simp only [hz, ite_false]
      split
      · rename_i k0 a0 hk0 _
        have hne : key ≠ k0 := fun e => h0 hz (e ▸ hk0)
        rw [put_account_ne _ _ _ _ hne]
        simpa [hz] using main b
      · simpa [hz] using main b

/-- Committing a failed transaction: the fee payer holds its balance less
the fee, every other account what it held (the nonce account's data
changes, not its balance). -/
theorem commitAccounts_failed_lamports (b : SlotBank) (sigs : Nat) (o : TxnOutcome)
    (hstage : o.stage = .feesOnly ∨ o.stage = .executed) (herr : o.error.isNone = false)
    (hnodup : o.keys.toList.Nodup)
    (hsize : o.before.size = o.keys.size) (hpos : 0 < o.keys.size)
    (hbefore : ∀ i, i < o.keys.size → (o.before[i]!).lamports = (b.get o.keys[i]!).lamports)
    (hnonce : ∀ n, o.nonce = some n → n.index < o.keys.size) :
    ∀ j, j < o.keys.size →
      ((b.commitAccounts sigs o).get o.keys[j]!).lamports
        = if j = 0 then o.feePayerLamports else (b.get o.keys[j]!).lamports := by
  intro j hj
  simp only [get] at hbefore ⊢
  -- Name the fee payer and its state before.
  obtain ⟨k0, hk0, hk0'⟩ : ∃ k, o.keys[0]? = some k ∧ o.keys[0]! = k := ⟨o.keys[0]!, by simp [hpos], rfl⟩
  obtain ⟨a0, hb0, -⟩ : ∃ a, o.before[0]? = some a ∧ o.before[0]! = a :=
    ⟨o.before[0]!, by simp [hsize, hpos], rfl⟩
  have self : ∀ (b' : SlotBank) (k : Pubkey) (a : Account),
      (((b'.put k a).account k).getD emptyAccount).lamports = a.lamports := by
    intro b' k a
    by_cases h : a.lamports = 0 <;> simp [put, h, emptyAccount]
  -- The fee payer step, on any bank.
  have payer : ∀ b' : SlotBank,
      (((b'.put k0 { a0 with lamports := o.feePayerLamports }).account o.keys[j]!).getD emptyAccount).lamports
        = if j = 0 then o.feePayerLamports else ((b'.account o.keys[j]!).getD emptyAccount).lamports := by
    intro b'
    by_cases hj0 : j = 0
    · subst hj0; rw [hk0']; simp [self]
    · simp only [hj0, ite_false]
      rw [put_account_ne _ _ _ _ (hk0' ▸ getBang_ne_of_nodup hnodup hj0 hj hpos)]
  unfold commitAccounts rollback
  rcases hstage with hs | hs <;> simp only [hs, herr, Bool.false_eq_true, ite_false]
  all_goals
    cases hn : o.nonce with
    | none =>
      simp only [Option.map_none, reduceCtorEq, ite_false, hk0, hb0]
      exact payer b
    | some n =>
      have hlt := hnonce n hn
      obtain ⟨kn, hkn, hkn'⟩ : ∃ k, o.keys[n.index]? = some k ∧ o.keys[n.index]! = k :=
        ⟨o.keys[n.index]!, by simp [hlt], rfl⟩
      obtain ⟨an, hbn, hbn'⟩ : ∃ a, o.before[n.index]? = some a ∧ o.before[n.index]! = a :=
        ⟨o.before[n.index]!, by simp [hsize, hlt], rfl⟩
      simp only [hkn, hbn, Option.map_some, Option.some.injEq]
      by_cases hz : n.index = 0
      · simp only [hz, ite_true]
        have hkk : kn = k0 := by rw [← hkn', ← hk0', hz]
        subst hkk
        by_cases hj0 : j = 0
        · subst hj0; rw [hk0']; simp [self]
        · simp only [hj0, ite_false]
          rw [put_account_ne _ _ _ _ (hk0' ▸ getBang_ne_of_nodup hnodup hj0 hj hpos)]
      · simp only [hz, ite_false, hk0, hb0]
        rw [payer]
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, ite_false]
          by_cases hjn : j = n.index
          · subst hjn
            rw [hkn', self, ← hbn']
            show o.before[n.index]!.lamports = _
            rw [← hkn']; exact hbefore _ hj
          · rw [put_account_ne _ _ _ _ (hkn' ▸ getBang_ne_of_nodup hnodup hjn hj hlt)]

/-! ## `commit` -/

/-- A rejected transaction is not committed. -/
theorem commit_rejected (b : SlotBank) (tx : Txn) {o : TxnOutcome} (h : o.stage = .rejected) :
    b.commit tx o = b := by
  unfold commit; simp [h]

/-- Cost accounting and the status cache do not touch accounts. -/
theorem commit_account_eq (b : SlotBank) (tx : Txn) (o : TxnOutcome) (h : o.stage ≠ .rejected) :
    (b.commit tx o).account = (b.commitAccounts tx.numSignatures o).account := by
  unfold commit
  simp only [h, ite_false]
  split
  · split <;> rfl
  · rfl

/-- The same for `commit`, which also accounts for the transaction's cost. -/
theorem commit_account (b : SlotBank) (tx : Txn) (o : TxnOutcome) (k : Pubkey)
    (hk : k ∉ o.keys) : (b.commit tx o).account k = b.account k := by
  unfold commit
  split
  · rfl
  · simp only []
    split
    · split <;> exact commitAccounts_account b tx.numSignatures o k hk
    · exact commitAccounts_account b tx.numSignatures o k hk

/-- **Only writable accounts change.**  Committing a transaction leaves
untouched every account that the transaction does not list as writable,
other than its fee payer and its nonce account.  This holds for every
outcome and whatever the transaction's programs do. -/
theorem commit_unwritten (b : SlotBank) (tx : Txn) (o : TxnOutcome) (k : Pubkey)
    (hk : ∀ i : Nat, o.keys[i]? = some k →
      i ≠ 0 ∧ o.writable[i]? ≠ some true ∧ ∀ n, o.nonce = some n → n.index ≠ i) :
    (b.commit tx o).account k = b.account k := by
  by_cases hs : o.stage = .rejected
  · rw [commit_rejected b tx hs]
  rw [commit_account_eq b tx o hs, commitAccounts_account_cases]
  split
  · rfl
  · split
    · exact foldl_commitStep_account o k (fun i hi => (hk i hi).2.1) _ b
    · exact rollback_account b o k (fun h => (hk 0 h).1 rfl)
        (fun n hn h => (hk n.index h).2.2 n hn rfl)

/-- **A failed transaction is discarded.**  Committing a transaction that
failed, whatever its programs did before failing, changes no account other
than its fee payer and its nonce account. -/
theorem commit_failed_untouched (b : SlotBank) (tx : Txn) (o : TxnOutcome) (k : Pubkey)
    (herr : o.error.isNone = false)
    (hpayer : o.keys[0]? ≠ some k)
    (hnonce : ∀ n, o.nonce = some n → o.keys[n.index]? ≠ some k) :
    (b.commit tx o).account k = b.account k := by
  by_cases hs : o.stage = .rejected
  · rw [commit_rejected b tx hs]
  rw [commit_account_eq b tx o hs, commitAccounts_account_cases]
  split
  · rfl
  · simp only [herr, Bool.false_eq_true, ite_false]
    exact rollback_account b o k hpayer hnonce

/-- The value of an actual bank key in a successful transaction. Read-only
accounts retain the old bank value. The endpoint can be any transaction slot. -/
theorem commit_success_at (b : SlotBank) (tx : Txn) (o : TxnOutcome) (executed : o.stage = .executed)
    (ok : o.error = none) (unique : o.keys.toList.Nodup) {i : Nat} {key : Pubkey}
    (slot : o.keys[i]? = some key) : (b.commit tx o).account key = o.storedAt i (b.account key) := by
  have room := (Array.getElem?_eq_some_iff.mp slot).choose
  rw [commit_account_eq _ _ _ (executed ▸ (by decide : TxnStage.executed ≠ .rejected)),
    commitAccounts_success_account _ _ _ executed ok, foldl_commitStep_at o slot unique]
  simp [room]

/-! ## What commit leaves alone besides accounts -/

theorem foldl_put_processed (o : TxnOutcome) :
    ∀ (l : List Nat) (b : SlotBank),
      (l.foldl (commitStep o) b).processed = b.processed := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons i rest ih => intro b; rw [List.foldl_cons, ih]; unfold commitStep; split <;> rfl

/-- Storing a transaction's accounts leaves the status cache alone. -/
theorem commitAccounts_processed (b : SlotBank) (n : Nat) (o : TxnOutcome) :
    (b.commitAccounts n o).processed = b.processed := by
  unfold commitAccounts rollback
  repeat' split
  all_goals first | rfl | exact foldl_put_processed o _ b | simp [put]

theorem foldl_put_queue (o : TxnOutcome) :
    ∀ (l : List Nat) (b : SlotBank),
      (l.foldl (commitStep o) b).blockhashQueue = b.blockhashQueue := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons i rest ih => intro b; rw [List.foldl_cons, ih]; unfold commitStep; split <;> rfl

theorem commitAccounts_blockhashQueue (b : SlotBank) (n : Nat) (o : TxnOutcome) :
    (b.commitAccounts n o).blockhashQueue = b.blockhashQueue := by
  unfold commitAccounts rollback
  repeat' split
  all_goals first | rfl | exact foldl_put_queue o _ b | simp [put]

/-- Committing a transaction does not change the blockhash queue. -/
theorem commit_blockhashQueue (b : SlotBank) (tx : Txn) (o : TxnOutcome) :
    (b.commit tx o).blockhashQueue = b.blockhashQueue := by
  unfold commit
  split
  · rfl
  · simp only []
    split
    · split
      · exact commitAccounts_blockhashQueue b _ o
      · exact commitAccounts_blockhashQueue b _ o
    · exact commitAccounts_blockhashQueue b _ o

end SlotBank

end Svm
