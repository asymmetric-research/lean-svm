import Svm.Spec.BlockTxns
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
  (`commit_account` in `Svm/Spec/BlockTxns.lean`), and so is one it names but may not write
  (`commit_unwritten`, `commit_failed_untouched`).

Storing the accounts leaves the status cache and the blockhash queue alone
(`commitAccounts_processed`, `commit_blockhashQueue`).

Together with the account locks, `commit_account` is what lets
transactions with disjoint accounts be executed in any order.
-/

namespace Svm

/-- A slot's effect on its bank key, including missing and read-only slots. -/
def storedAt (writable : Array Bool) (after : Array Account) (i : Nat) (old : Option Account) : Option Account :=
  match after[i]?, writable[i]? with
  | some a, some true => a.stored?
  | _, _ => old

def TxnOutcome.storedAt (o : TxnOutcome) (i : Nat) (old : Option Account) : Option Account :=
  match o.after[i]?, o.writable[i]? with
  | some a, some true => a.stored?
  | _, _ => old

theorem TxnOutcome.admitted?_of_paid? {o : TxnOutcome} {p : PaidTxn} (h : o.paid? = some p) :
    o.admitted? = some p.admitted := by
  cases o <;> cases h <;> rfl

namespace SlotBank

/-! ## Storing one account -/

theorem put_account_self (b : SlotBank) (key : Pubkey) (a : Account) :
    ((b.put key a).account key).getD emptyAccount = emptyAccount ∨
    ((b.put key a).account key).getD emptyAccount = a := by
  by_cases h : a.lamports = 0 <;> simp [account_put, Account.stored?, h]

/-! ## A successful transaction: `commitStep` -/

private theorem commitStep_at (keys : Array Pubkey) (writable : Array Bool) (after : Array Account)
    (b : SlotBank) {i : Nat} {key : Pubkey} (slot : keys[i]? = some key) :
    (commitStep keys writable after b i).account key = storedAt writable after i (b.account key) := by
  cases write : writable[i]? with
  | none => cases post : after[i]? <;> simp [commitStep, storedAt, slot, post, write]
  | some w =>
    cases w <;> cases post : after[i]? <;>
      simp [commitStep, storedAt, slot, post, write, account_put]

private theorem commitStep_other (keys : Array Pubkey) (writable : Array Bool) (after : Array Account)
    (b : SlotBank) (i : Nat) {key : Pubkey} (apart : keys[i]? ≠ some key) :
    (commitStep keys writable after b i).account key = b.account key := by
  unfold commitStep
  split
  · rename_i k a keyAt _ _
    exact put_account_ne _ _ _ _ (fun eq => apart (eq ▸ keyAt))
  · rfl

theorem foldl_commitStep_at (keys : Array Pubkey) (writable : Array Bool) (after : Array Account)
    {i : Nat} {key : Pubkey} (slot : keys[i]? = some key)
    (unique : keys.toList.Nodup) (indices : List Nat) (b : SlotBank) :
    (indices.foldl (commitStep keys writable after) b).account key =
      if i ∈ indices then storedAt writable after i (b.account key) else b.account key := by
  induction indices generalizing b with
  | nil => simp
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    by_cases same : j = i
    · subst j
      rw [commitStep_at keys writable after b slot]
      simp only [List.mem_cons, true_or, ite_true]
      by_cases again : i ∈ rest
      · simp only [again, ite_true, storedAt]
        cases after[i]? <;> cases writable[i]? <;> try rfl
        rename_i flag
        cases flag <;> rfl
      · simp [again]
    · have apart : keys[j]? ≠ some key := by
        intro other
        have bound : j < keys.toList.length := (Array.getElem?_eq_some_iff.mp other).choose
        exact same ((unique.getElem?_inj bound).mp (by simpa using other.trans slot.symm))
      rw [commitStep_other keys writable after b j apart]
      simp [Ne.symm same]


/-- Storing a successful transaction's accounts, in lamports: each key holds
what execution left if it is writable, and what it held otherwise. -/
theorem commitSteps_lamports (keys : Array Pubkey) (writable : Array Bool) (after : Array Account)
    (hnodup : keys.toList.Nodup) (hafter : after.size = keys.size) (b : SlotBank) {j : Nat} (hj : j < keys.size) :
    (((List.range keys.size).foldl (commitStep keys writable after) b).get keys[j]!).lamports
      = if writable.getD j false = true then (after[j]!).lamports else (b.get keys[j]!).lamports := by
  have slot : keys[j]? = some keys[j]! := by simp [hj]
  have hlt : j < after.size := hafter ▸ hj
  unfold get
  rw [foldl_commitStep_at keys writable after slot hnodup, ite_eq_left (List.mem_range.mpr hj)]
  unfold storedAt
  rw [show after[j]? = some after[j]! by simp [hlt]]
  cases hw : writable[j]? with
  | none => simp [Array.getD_eq_getD_getElem?, hw]
  | some w =>
    cases w
    · simp [Array.getD_eq_getD_getElem?, hw]
    · simp only [Array.getD_eq_getD_getElem?, hw, Option.getD_some, ite_true, Account.stored?]
      split <;> simp_all [emptyAccount]
/-! ## Committing the outcome -/

theorem commitAccounts_rejected (b : SlotBank) (sigs : Nat) (o : TxnOutcome)
    (rejected : o.stage = .rejected) : b.commitAccounts sigs o = b := by
  cases o <;> first | rfl | contradiction

theorem commitAccounts_noop_account (b : SlotBank) (sigs : Nat) (o : TxnOutcome)
    (hstage : o.stage = .noop) : (b.commitAccounts sigs o).account = b.account := by
  cases o <;> first | rfl | contradiction

/-- The accounts after committing a successful transaction. -/
theorem commitAccounts_success_account (b : SlotBank) (sigs : Nat) (o : TxnOutcome) (herr : o.error = none) :
    (b.commitAccounts sigs o).account =
      ((List.range o.keys.size).foldl (commitStep o.keys o.writable o.after) b).account := by
  cases o with
  | rejected | noop | feesOnly => contradiction
  | executed _ err => cases err <;> first | rfl | contradiction

theorem commitAccounts_paid_failed_account (b : SlotBank) (sigs : Nat) {o : TxnOutcome} {p : PaidTxn}
    (hp : o.paid? = some p) (herr : o.error.isNone = false) :
    (b.commitAccounts sigs o).account = (b.rollback p).account := by
  cases o with
  | rejected | noop => contradiction
  | feesOnly => cases hp; rfl
  | executed _ err => cases hp; cases err <;> first | contradiction | rfl

theorem paid?_of_charged {o : TxnOutcome} (h : o.stage = .feesOnly ∨ o.stage = .executed) :
    ∃ p, o.paid? = some p := by
  cases o with
  | rejected | noop => simp [TxnOutcome.stage] at h
  | feesOnly p _ _ => exact ⟨p, rfl⟩
  | executed r _ => exact ⟨r.toPaidTxn, rfl⟩

private theorem rollback_nonce (b : SlotBank) (p : PaidTxn) (n : NonceInfo)
    (key : Pubkey) (acct : Account)
    (hn : p.admitted.nonce = some n) (hk : p.admitted.keys[n.index]? = some key) (hb : p.admitted.before[n.index]? = some acct)
    (h0 : n.index ≠ 0 → p.admitted.keys[0]? ≠ some key) :
    ((b.rollback p).account key).getD emptyAccount = emptyAccount ∨
    (((b.rollback p).account key).getD emptyAccount).data = n.advancedData := by
  have main : ∀ b' : SlotBank,
      ((b'.put key { acct with data := n.advancedData
                               lamports := if n.index = 0 then p.feePayerLamports else acct.lamports }).account key).getD
          emptyAccount = emptyAccount ∨
      (((b'.put key { acct with data := n.advancedData
                                lamports := if n.index = 0 then p.feePayerLamports else acct.lamports }).account key).getD
          emptyAccount).data = n.advancedData := by
    intro b'
    rcases put_account_self b' key { acct with data := n.advancedData
                                               lamports := if n.index = 0 then p.feePayerLamports else acct.lamports } with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h])
  unfold rollback
  simp only [hn, hk, hb, Option.map_some, Option.some.injEq]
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

/-- Committing a failed transaction that used a durable nonce leaves the
nonce account either gone or holding the advanced data. -/
theorem commitAccounts_failed_nonce (b : SlotBank) (sigs : Nat) (o : TxnOutcome) (n : NonceInfo)
    (key : Pubkey) (acct : Account)
    (hstage : o.stage = .feesOnly ∨ o.stage = .executed) (herr : o.error.isNone = false)
    (hn : o.nonce = some n) (hk : o.keys[n.index]? = some key) (hb : o.before[n.index]? = some acct)
    (h0 : n.index ≠ 0 → o.keys[0]? ≠ some key) :
    ((b.commitAccounts sigs o).account key).getD emptyAccount = emptyAccount ∨
    (((b.commitAccounts sigs o).account key).getD emptyAccount).data = n.advancedData := by
  obtain ⟨p, hp⟩ := paid?_of_charged hstage
  have had := o.admitted?_of_paid? hp
  rw [commitAccounts_paid_failed_account b sigs hp herr]
  exact rollback_nonce b p n key acct (by simpa [TxnOutcome.nonce, had] using hn)
    (by simpa [TxnOutcome.keys, had] using hk) (by simpa [TxnOutcome.before, had] using hb)
    (by simpa [TxnOutcome.keys, had] using h0)

private theorem rollback_lamports (b : SlotBank) (p : PaidTxn)
    (hnodup : p.admitted.keys.toList.Nodup)
    (hsize : p.admitted.before.size = p.admitted.keys.size) (hpos : 0 < p.admitted.keys.size)
    (hbefore : ∀ i, i < p.admitted.keys.size → (p.admitted.before[i]!).lamports = (b.get p.admitted.keys[i]!).lamports)
    (hnonce : ∀ n, p.admitted.nonce = some n → n.index < p.admitted.keys.size) :
    ∀ j, j < p.admitted.keys.size →
      ((b.rollback p).get p.admitted.keys[j]!).lamports
        = if j = 0 then p.feePayerLamports else (b.get p.admitted.keys[j]!).lamports := by
  intro j hj
  simp only [get] at hbefore ⊢
  -- Name the fee payer and its state before.
  obtain ⟨k0, hk0, hk0'⟩ : ∃ k, p.admitted.keys[0]? = some k ∧ p.admitted.keys[0]! = k := ⟨p.admitted.keys[0]!, by simp [hpos], rfl⟩
  obtain ⟨a0, hb0, -⟩ : ∃ a, p.admitted.before[0]? = some a ∧ p.admitted.before[0]! = a :=
    ⟨p.admitted.before[0]!, by simp [hsize, hpos], rfl⟩
  have self : ∀ (b' : SlotBank) (k : Pubkey) (a : Account),
      (((b'.put k a).account k).getD emptyAccount).lamports = a.lamports := by
    intro b' k a
    by_cases h : a.lamports = 0 <;> simp [account_put, Account.stored?, h, emptyAccount]
  -- The fee payer step, on any bank.
  have payer : ∀ b' : SlotBank,
      (((b'.put k0 { a0 with lamports := p.feePayerLamports }).account p.admitted.keys[j]!).getD emptyAccount).lamports
        = if j = 0 then p.feePayerLamports else ((b'.account p.admitted.keys[j]!).getD emptyAccount).lamports := by
    intro b'
    by_cases hj0 : j = 0
    · subst hj0; rw [hk0']; simp [self]
    · simp only [hj0, ite_false]
      rw [put_account_ne _ _ _ _ (hk0' ▸ getBang_ne_of_nodup hnodup hj0 hj hpos)]
  simp only [rollback]
  cases hn : p.admitted.nonce with
  | none =>
    simp only [Option.map_none, reduceCtorEq, ite_false, hk0, hb0]
    exact payer b
  | some n =>
    have hlt := hnonce n hn
    obtain ⟨kn, hkn, hkn'⟩ : ∃ k, p.admitted.keys[n.index]? = some k ∧ p.admitted.keys[n.index]! = k :=
      ⟨p.admitted.keys[n.index]!, by simp [hlt], rfl⟩
    obtain ⟨an, hbn, hbn'⟩ : ∃ a, p.admitted.before[n.index]? = some a ∧ p.admitted.before[n.index]! = a :=
      ⟨p.admitted.before[n.index]!, by simp [hsize, hlt], rfl⟩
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
          show p.admitted.before[n.index]!.lamports = _
          rw [← hkn']; exact hbefore _ hj
        · rw [put_account_ne _ _ _ _ (hkn' ▸ getBang_ne_of_nodup hnodup hjn hj hlt)]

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
  obtain ⟨p, hp⟩ := paid?_of_charged hstage
  have had := o.admitted?_of_paid? hp
  simp only [TxnOutcome.keys, TxnOutcome.before, TxnOutcome.nonce, TxnOutcome.feePayerLamports,
    had, hp, Option.map_some, Option.getD_some, Option.bind_some] at hnodup hsize hpos hbefore hnonce ⊢
  intro j hj
  simpa only [get, commitAccounts_paid_failed_account b sigs hp herr] using
    rollback_lamports b p hnodup hsize hpos hbefore hnonce j hj

/-! ## `commit` -/

/-- A rejected transaction is not committed. -/
theorem commit_rejected (b : SlotBank) (tx : Txn) {o : TxnOutcome} (h : o.stage = .rejected) :
    b.commit tx o = .error .rejected := by
  cases o <;> first | rfl | contradiction

/-- **Only writable accounts change.**  Committing a transaction leaves
untouched every account that the transaction does not list as writable,
other than its fee payer and its nonce account.  This holds for every
outcome and whatever the transaction's programs do. -/
theorem commit_unwritten (b : SlotBank) (tx : Txn) (o : TxnOutcome) (k : Pubkey)
    (hk : ∀ i : Nat, o.keys[i]? = some k →
      i ≠ 0 ∧ o.writable[i]? ≠ some true ∧ ∀ n, o.nonce = some n → n.index ≠ i) :
    (b.commitAccounts tx.numSignatures o).account k = b.account k := by
  have payer := fun h => (hk 0 h).1 rfl
  have nonce := fun (n : NonceInfo) hn h => (hk n.index h).2.2 n hn rfl
  cases o with
  | rejected | noop => rfl
  | feesOnly p _ _ => exact rollback_account b p k payer nonce
  | executed r err =>
    cases err with
    | none =>
      exact foldl_commitStep_account r.admitted.keys r.admitted.writable r.after k
        (fun i hi => (hk i hi).2.1) _ b
    | some _ => exact rollback_account b r.toPaidTxn k payer nonce

/-- **A failed transaction is discarded.**  Committing a transaction that
failed, whatever its programs did before failing, changes no account other
than its fee payer and its nonce account. -/
theorem commitAccounts_failed_untouched (b : SlotBank) (numSignatures : Nat) (o : TxnOutcome) (k : Pubkey)
    (herr : o.error.isNone = false)
    (hpayer : o.keys[0]? ≠ some k)
    (hnonce : ∀ n, o.nonce = some n → o.keys[n.index]? ≠ some k) :
    (b.commitAccounts numSignatures o).account k = b.account k := by
  cases hp : o.paid? with
  | none => cases o <;> first | rfl | contradiction
  | some p =>
    have had := o.admitted?_of_paid? hp
    rw [commitAccounts_paid_failed_account b numSignatures hp herr]
    exact rollback_account b p k (by simpa [TxnOutcome.keys, had] using hpayer)
      (by simpa [TxnOutcome.keys, TxnOutcome.nonce, had] using hnonce)

theorem commit_failed_untouched (b : SlotBank) (tx : Txn) (o : TxnOutcome) (k : Pubkey)
    (herr : o.error.isNone = false) (hpayer : o.keys[0]? ≠ some k)
    (hnonce : ∀ n, o.nonce = some n → o.keys[n.index]? ≠ some k) :
    (b.commitAccounts tx.numSignatures o).account k = b.account k :=
  b.commitAccounts_failed_untouched tx.numSignatures o k herr hpayer hnonce

/-- The value of an actual bank key in a successful transaction. Read-only
accounts retain the old bank value. The endpoint can be any transaction slot. -/
theorem commit_success_at (b : SlotBank) (tx : Txn) (o : TxnOutcome)
    (ok : o.error = none) (unique : o.keys.toList.Nodup) {i : Nat} {key : Pubkey}
    (slot : o.keys[i]? = some key) : (b.commitAccounts tx.numSignatures o).account key = o.storedAt i (b.account key) := by
  have room := (Array.getElem?_eq_some_iff.mp slot).choose
  rw [commitAccounts_success_account _ _ _ ok, foldl_commitStep_at _ _ _ slot unique]
  simp [room, TxnOutcome.storedAt, storedAt]

/-! ## What commit leaves alone besides accounts -/

private theorem commitAccounts_preserves {f : SlotBank → α}
    (hput : ∀ (b : SlotBank) k a, f (b.put k a) = f b)
    (hfees : ∀ (b : SlotBank) s e p,
      f { b with signatureCount := s, executionFees := e, priorityFees := p } = f b)
    (b : SlotBank) (n : Nat) (o : TxnOutcome) : f (b.commitAccounts n o) = f b := by
  have hfold (keys : Array Pubkey) (writable : Array Bool) (after : Array Account) :
      ∀ (l : List Nat) (b : SlotBank), f (l.foldl (commitStep keys writable after) b) = f b := by
    intro l; induction l with
    | nil => intro b; rfl
    | cons _ _ ih => intro b; rw [List.foldl_cons, ih]; unfold commitStep; split <;> simp [hput]
  have hrb (p : PaidTxn) : f (b.rollback p) = f b := by
    unfold rollback
    dsimp only
    repeat' split
    all_goals simp [hput]
  cases o with
  | rejected => rfl
  | noop => exact hfees b _ _ _
  | feesOnly p _ _ => exact (hfees _ _ _ _).trans (hrb p)
  | executed r err =>
    cases err with
    | none => exact (hfees _ _ _ _).trans (hfold _ _ _ _ b)
    | some _ => exact (hfees _ _ _ _).trans (hrb r.toPaidTxn)

/-- Storing a transaction's accounts leaves the status cache alone. -/
theorem commitAccounts_processed (b : SlotBank) (n : Nat) (o : TxnOutcome) :
    (b.commitAccounts n o).processed = b.processed :=
  commitAccounts_preserves (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) b n o

theorem commitAccounts_blockhashQueue (b : SlotBank) (n : Nat) (o : TxnOutcome) :
    (b.commitAccounts n o).blockhashQueue = b.blockhashQueue :=
  commitAccounts_preserves (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) b n o

/-- Committing a transaction does not change the blockhash queue. -/
theorem commit_blockhashQueue {b next : SlotBank} {tx : Txn} {o : TxnOutcome}
    (hc : b.commit tx o = .ok next) : next.blockhashQueue = b.blockhashQueue := by
  unfold commit at hc
  split at hc <;> simp only [reduceCtorEq] at hc
  split at hc <;> simp only [reduceCtorEq, Except.ok.injEq] at hc
  subst next
  split <;> exact commitAccounts_blockhashQueue b _ o

end SlotBank

end Svm
