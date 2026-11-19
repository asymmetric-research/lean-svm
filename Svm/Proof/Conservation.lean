import Svm.Proof.Nonce
import Svm.Proof.Keeps.Txn

/-!
# Transactions conserve lamports

Whatever programs a transaction runs, the lamports in its accounts after it
is committed, plus the fee it paid, equal the lamports before.  The runtime
does not trust programs for this: after execution it adds up the writable
accounts (`checkAfter`) and fails the transaction if the total moved.
-/

namespace Svm

/-! ## Sums -/

/-- Sum of `f` over `0 .. n-1`. -/
def sumTo (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

theorem sumTo_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) : sumTo n f = sumTo n g := by
  unfold sumTo
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem sum_map_ite (l : List Nat) (w : Nat → Bool) (x y : Nat → Nat) :
    (l.map fun i => if w i then x i else y i).sum
      = ((l.filter w).map x).sum + ((l.filter fun i => !w i).map y).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : w a <;> simp [List.filter, h, ih] <;> omega

/-- Changing the summand at one index. -/
theorem sum_map_update (l : List Nat) (hnd : l.Nodup) (j : Nat) (hj : j ∈ l) (f : Nat → Nat) (x : Nat) :
    (l.map fun i => if i = j then x else f i).sum + f j = (l.map f).sum + x := by
  induction l with
  | nil => cases hj
  | cons a t ih =>
    have hnd' := (List.nodup_cons.mp hnd)
    by_cases h : a = j
    · subst h
      have : (t.map fun i => if i = a then x else f i) = t.map f := by
        apply List.map_congr_left
        intro i hi
        have : i ≠ a := fun e => hnd'.1 (e ▸ hi)
        simp [this]
      simp [this]; omega
    · have hj' : j ∈ t := by
        cases hj with
        | head => exact absurd rfl h
        | tail _ h' => exact h'
      have := ih hnd'.2 hj'
      simp [h]; omega

/-! ## The fee payer and the balance check -/

/-- A validated fee payer has paid exactly the fee. -/
theorem validateFeePayer_ok {bank : Bank} {rent : ByteArray} {acct : Account} {fee l : Nat}
    (h : validateFeePayer bank rent acct fee = .ok l) : l + fee = acct.lamports := by
  unfold validateFeePayer at h
  simp only [] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i minBalance _
  split at h
  · simp at h
  rename_i hfee
  split at h
  · simp at h
  simp only [Except.ok.injEq] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hfee
  omega

/-- The balance check passed: the writable accounts hold in total what they
held when execution started (the fee payer after paying the fee). -/
theorem checkAfter_ok {bank : Bank} {rent : ByteArray} {keys : Array Pubkey} {writable : Array Bool}
    {before after : Array Account} {fpl : Nat}
    (h : checkAfter bank rent keys writable before after fpl = .ok ()) :
    ((((List.range keys.size).filter fun i => writable.getD i false).map fun i =>
        if i = 0 then fpl else (before[i]!).lamports).sum
      = (((List.range keys.size).filter fun i => writable.getD i false).map fun i =>
        (after[i]!).lamports).sum) := by
  unfold checkAfter at h
  simp only [] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hsum
  simpa using hsum

/-! ## What a transaction's outcome can be -/

/-- The outcomes of an admitted transaction: rejected; included without
effect and without fee; or the fee payer paid the fee, and then the
transaction either failed or passed the balance check. -/
theorem executeAdmitted_cases (bank : Bank) (tx : Txn) (a : Admitted)
    (hbase : a.base = { stage := .rejected, keys := a.keys, writable := a.writable, before := a.before
                        budget := a.budget, computeUnitsLeft := a.budget.unitLimit }) :
    (executeAdmitted bank tx a).stage = .rejected ∨
    ((executeAdmitted bank tx a).stage = .noop ∧ (executeAdmitted bank tx a).signatureFee = 0 ∧
      (executeAdmitted bank tx a).priorityFee = 0) ∨
    (∃ l, validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
            (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1)) = .ok l ∧
      (executeAdmitted bank tx a).feePayerLamports = l ∧
      (executeAdmitted bank tx a).signatureFee = tx.signatureFee ∧
      (executeAdmitted bank tx a).priorityFee = a.budget.priorityFee ∧
      ((((executeAdmitted bank tx a).stage = .feesOnly ∨ (executeAdmitted bank tx a).stage = .executed) ∧
          (executeAdmitted bank tx a).error.isNone = false) ∨
       ((executeAdmitted bank tx a).stage = .executed ∧ (executeAdmitted bank tx a).error = none ∧
          checkAfter bank a.rent a.keys a.writable a.before (executeAdmitted bank tx a).after l = .ok ()))) := by
  unfold executeAdmitted
  simp only []
  split
  · -- The fee payer cannot pay.
    split
    · right; left; simp [hbase]
    · left; simp [hbase]
  · rename_i l hval
    have hval' : validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
        (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1)) = .ok l := by
      split at hval
      · exact hval
      · simp at hval
    right; right
    refine ⟨l, hval', ?_⟩
    split
    · exact ⟨rfl, rfl, rfl, Or.inl ⟨Or.inl rfl, rfl⟩⟩
    · split
      · exact ⟨rfl, rfl, rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩
      · split
        · exact ⟨rfl, rfl, rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩
        · rename_i hchk
          exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, by simp [hbase], hchk⟩⟩

/-! ## Distinct accounts -/

/-- The accounts of an admitted transaction are pairwise distinct. -/
theorem keys_distinct (keys : Array Pubkey)
    (hdup : ¬ ((List.range keys.size).any fun i => (keys.extract (i + 1) keys.size).contains keys[i]!) = true)
    {i j : Nat} (hij : i < j) (hj : j < keys.size) : keys[i]! ≠ keys[j]! := by
  intro heq
  apply hdup
  rw [List.any_eq_true]
  refine ⟨i, by simp; omega, ?_⟩
  apply Array.contains_eq_true_of_mem
  rw [Array.mem_extract_iff_getElem]
  refine ⟨j - (i + 1), by omega, ?_⟩
  have e : i + 1 + (j - (i + 1)) = j := by omega
  simp only [e]
  rw [heq]
  simp [hj]

theorem keys_ne (keys : Array Pubkey)
    (hdup : ¬ ((List.range keys.size).any fun i => (keys.extract (i + 1) keys.size).contains keys[i]!) = true)
    {i j : Nat} (hij : i ≠ j) (hi : i < keys.size) (hj : j < keys.size) : keys[i]! ≠ keys[j]! := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact keys_distinct keys hdup h hj
  · exact fun e => keys_distinct keys hdup h hi e.symm

/-! ## Storing accounts -/

namespace SlotBank

theorem put_get_self (b : SlotBank) (k : Pubkey) (a : Account) :
    ((b.put k a).get k).lamports = a.lamports := by
  by_cases h : a.lamports = 0 <;> simp [put, get, h, emptyAccount]

theorem put_get_ne (b : SlotBank) (k k' : Pubkey) (a : Account) (h : k' ≠ k) :
    (b.put k a).get k' = b.get k' := by
  simp [put, get, h]

/-- One step of committing a successful transaction: store account `i` if
it is writable. -/
def commitStep (o : TxnOutcome) (b : SlotBank) (i : Nat) : SlotBank :=
  match o.keys[i]?, o.after[i]?, o.writable[i]? with
  | some k, some a, some true => b.put k a
  | _, _, _ => b

/-- Committing a successful transaction: every writable account holds what
execution left, every other account what it held. -/
theorem foldl_put_lamports (o : TxnOutcome)
    (hdup : ¬ ((List.range o.keys.size).any fun i =>
      (o.keys.extract (i + 1) o.keys.size).contains o.keys[i]!) = true)
    (hafter : o.after.size = o.keys.size) :
    ∀ (l : List Nat) (b : SlotBank), l.Nodup → (∀ i ∈ l, i < o.keys.size) →
      ∀ j, j < o.keys.size →
        (((l.foldl (commitStep o) b).get o.keys[j]!).lamports
          = if j ∈ l ∧ o.writable.getD j false = true then (o.after[j]!).lamports
            else (b.get o.keys[j]!).lamports) := by
  intro l
  induction l with
  | nil => intro b _ _ j _; simp
  | cons a t ih =>
    intro b hnd hl j hj
    have hnd' := List.nodup_cons.mp hnd
    have ha : a < o.keys.size := hl a (List.mem_cons_self ..)
    have hka : o.keys[a]? = some o.keys[a]! := by simp [ha]
    have haa : o.after[a]? = some o.after[a]! := by simp [hafter, ha]
    rw [List.foldl_cons, ih _ hnd'.2 (fun i hi => hl i (List.mem_cons_of_mem _ hi)) j hj]
    by_cases hja : j = a
    · subst hja
      have hnot : ¬ j ∈ t := hnd'.1
      simp only [hnot, false_and, ite_false, List.mem_cons, true_or, true_and]
      unfold commitStep
      rw [hka, haa]
      cases hw : o.writable[j]? with
      | none => simp [hw, Array.getD_eq_getD_getElem?]
      | some w =>
        cases w with
        | true => simp [hw, Array.getD_eq_getD_getElem?, put_get_self]
        | false => simp [hw, Array.getD_eq_getD_getElem?]
    · have hne : o.keys[j]! ≠ o.keys[a]! := keys_ne o.keys hdup hja hj ha
      have hstep : ((commitStep o b a).get o.keys[j]!) = b.get o.keys[j]! := by
        unfold commitStep
        rw [hka, haa]
        split
        · rename_i k x hk _ _
          simp only [Option.some.injEq] at hk
          subst hk
          exact put_get_ne _ _ _ _ hne
        · rfl
      simp only [List.mem_cons, hja, false_or, hstep]

/-- Committing a failed transaction: the fee payer holds its balance less
the fee, every other account what it held (the nonce account's data
changes, not its balance). -/
theorem commitAccounts_failed_lamports (b : SlotBank) (sigs : Nat) (o : TxnOutcome)
    (hstage : o.stage = .feesOnly ∨ o.stage = .executed) (herr : o.error.isNone = false)
    (hdup : ¬ ((List.range o.keys.size).any fun i =>
      (o.keys.extract (i + 1) o.keys.size).contains o.keys[i]!) = true)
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
      rw [put_account_ne _ _ _ _ (hk0' ▸ keys_ne o.keys hdup hj0 hj hpos)]
  unfold commitAccounts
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
          rw [put_account_ne _ _ _ _ (hk0' ▸ keys_ne o.keys hdup hj0 hj hpos)]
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
          · rw [put_account_ne _ _ _ _ (hkn' ▸ keys_ne o.keys hdup hjn hj hlt)]

/-- The lamports in the accounts `keys` name. -/
def lamportsAt (b : SlotBank) (keys : Array Pubkey) : Nat :=
  sumTo keys.size fun i => (b.get keys[i]!).lamports

end SlotBank

/-! ## Conservation -/

theorem validateFeePayer_pos {bank : Bank} {rent : ByteArray} {acct : Account} {fee l : Nat}
    (h : validateFeePayer bank rent acct fee = .ok l) : acct.lamports ≠ 0 := by
  unfold validateFeePayer at h
  simp only [] at h
  split at h
  · simp at h
  · assumption

/-- The outcome of an admitted transaction lists the admitted writability. -/
theorem executeAdmitted_writable (bank : Bank) (tx : Txn) (a : Admitted)
    (hbase : a.base = { stage := .rejected, keys := a.keys, writable := a.writable, before := a.before
                        budget := a.budget, computeUnitsLeft := a.budget.unitLimit }) :
    (executeAdmitted bank tx a).writable = a.writable := by
  unfold executeAdmitted
  simp only []
  repeat' split
  all_goals simp [hbase]

namespace SlotBank

theorem lamportsAt_congr {b b' : SlotBank} (keys : Array Pubkey) (h : b'.account = b.account) :
    b'.lamportsAt keys = b.lamportsAt keys := by
  unfold lamportsAt get; rw [h]

/-- The accounts after committing a successful transaction. -/
theorem commitAccounts_success_account (b : SlotBank) (sigs : Nat) (o : TxnOutcome)
    (hstage : o.stage = .executed) (herr : o.error = none) :
    (b.commitAccounts sigs o).account
      = ((List.range o.keys.size).foldl (commitStep o) b).account := by
  unfold commitAccounts
  simp only [hstage, herr, Option.isNone_none, ite_true]
  rfl

theorem commitAccounts_noop_account (b : SlotBank) (sigs : Nat) (o : TxnOutcome)
    (hstage : o.stage = .noop) : (b.commitAccounts sigs o).account = b.account := by
  unfold commitAccounts
  simp [hstage]

end SlotBank

namespace SlotBank

/-- **Transactions conserve lamports.**  For any transaction that is
included in a block, whatever its programs do: the lamports held by the
transaction's accounts after it is committed, plus the fee it paid, equal
the lamports they held before.  (Accounts the transaction does not name are
untouched: `commit_account`.)

Hypotheses, each about a corner the runtime leaves open:
* `hfee`: the fee fits in 64 bits;
* `hpayer`: if the transaction succeeds, its fee payer is writable after
  the demotion of reserved keys and program ids (otherwise the fee is
  collected but the fee payer's new balance is not stored).

That execution returns as many accounts as it was given is proved, for
every program (`executeAdmitted_after_size`). -/
theorem commit_conserves (b : SlotBank) (tx : Txn) (a : Admitted) (o : TxnOutcome)
    (ha : admitTxn b.toBank tx = .ok a) (ho : executeTxn b.toBank tx = o) (hs : o.stage ≠ .rejected)
    (hfee : tx.signatureFee + a.budget.priorityFee ≤ 2 ^ 64 - 1)
    (hpayer : o.stage = .executed → o.error = none → a.writable.getD 0 false = true) :
    (b.commit tx o).lamportsAt a.keys + (o.signatureFee + o.priorityFee) = b.lamportsAt a.keys := by
  obtain ⟨_, hbefore, hage, hdup, hbase⟩ := admitTxn_ok ha
  -- The outcome is the admitted transaction's, with the admitted accounts.
  have hshape : o = { executeAdmitted b.toBank tx a with
      keys := a.keys, before := a.before
      nonce := if (executeAdmitted b.toBank tx a).stage = .rejected then none else a.nonce } := by
    unfold executeTxn at ho
    simp only [ha] at ho
    split at ho
    · subst ho; simp at hs
    · exact ho.symm
  have hstage : o.stage = (executeAdmitted b.toBank tx a).stage := by rw [hshape]
  have herror : o.error = (executeAdmitted b.toBank tx a).error := by rw [hshape]
  have hsf : o.signatureFee = (executeAdmitted b.toBank tx a).signatureFee := by rw [hshape]
  have hpf : o.priorityFee = (executeAdmitted b.toBank tx a).priorityFee := by rw [hshape]
  have hfpl : o.feePayerLamports = (executeAdmitted b.toBank tx a).feePayerLamports := by rw [hshape]
  have haft : o.after = (executeAdmitted b.toBank tx a).after := by rw [hshape]
  have hkeys : o.keys = a.keys := by rw [hshape]
  have hafter : o.stage = .executed → o.error = none → o.after.size = a.keys.size := by
    intro hst _
    rw [haft, executeAdmitted_after_size b.toBank tx a (by rw [hbase]) (hstage ▸ hst), hbefore]
    simp
  have hbef : o.before = a.before := by rw [hshape]
  have hwr : o.writable = a.writable := by
    rw [hshape]; exact executeAdmitted_writable b.toBank tx a hbase
  have hnon : o.nonce = a.nonce := by
    rw [hshape]; simp only []
    rw [← hstage]; simp [hs]
  -- What the accounts held before.
  have hsize : a.before.size = a.keys.size := by rw [hbefore]; simp
  have hheld : ∀ i, i < a.keys.size → (a.before[i]!).lamports = (b.get a.keys[i]!).lamports := by
    intro i hi
    rw [hbefore]
    simp [get, toBank, hi]
  rw [lamportsAt_congr a.keys (commit_account_eq b tx o hs)]
  rcases executeAdmitted_cases b.toBank tx a hbase with hrej | ⟨hnoop, hz1, hz2⟩ | ⟨l, hval, hl, hsf', hpf', hrest⟩
  · exact absurd (hstage ▸ hrej) hs
  · -- Included without effect.
    rw [lamportsAt_congr a.keys (commitAccounts_noop_account b _ o (hstage ▸ hnoop)), hsf, hpf, hz1, hz2]
    simp
  · -- The fee payer paid the fee.
    have hpaid := validateFeePayer_ok hval
    have hpos : 0 < a.keys.size := by
      have := validateFeePayer_pos hval
      cases Nat.eq_zero_or_pos a.keys.size with
      | inl h0 =>
        have : a.before[0]? = none := by simp [hsize, h0]
        simp [this, emptyAccount] at *
      | inr h => exact h
    have h0 : (a.before[0]?.getD emptyAccount).lamports = (b.get a.keys[0]!).lamports := by
      rw [← hheld 0 hpos]; simp [hsize, hpos]
    have hmin : min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1)
        = tx.signatureFee + a.budget.priorityFee := Nat.min_eq_left hfee
    rw [hmin, h0] at hpaid
    -- In both remaining cases each account `j` ends with: the fee payer's
    -- paid balance for `j = 0`, its old balance otherwise.
    have key : (b.commitAccounts tx.numSignatures o).lamportsAt a.keys
        = sumTo a.keys.size fun j => if j = 0 then l else (b.get a.keys[j]!).lamports := by
      rcases hrest with ⟨hst, herr⟩ | ⟨hst, herr, hchk⟩
      · -- Failed: rollback.
        unfold lamportsAt
        apply sumTo_congr
        intro j hj
        have := commitAccounts_failed_lamports b tx.numSignatures o (hstage ▸ hst) (herror ▸ herr)
          (hkeys ▸ hdup) (by rw [hkeys, hbef]; exact hsize) (hkeys ▸ hpos)
          (by intro i hi; rw [hkeys] at hi ⊢; rw [hbef]; exact hheld i hi)
          (by
            intro n hn
            rw [hnon] at hn
            rw [hn] at hage
            obtain ⟨_, _, hacct, _⟩ := nonceUse_some (checkAge_nonce hage)
            rw [hkeys, ← hsize]
            exact (Array.getElem?_eq_some_iff.mp hacct).1)
          j (hkeys ▸ hj)
        rw [hkeys, hfpl, hl] at this
        exact this
      · -- Succeeded: the writable accounts were stored and they balance.
        have hst' : o.stage = .executed := hstage ▸ hst
        have herr' : o.error = none := herror ▸ herr
        have hw0 := hpayer hst' herr'
        have hsz := hafter hst' herr'
        rw [lamportsAt_congr a.keys (commitAccounts_success_account b _ o hst' herr')]
        have hsum := checkAfter_ok hchk
        rw [← haft] at hsum
        have hper : ∀ j, j < a.keys.size →
            ((((List.range a.keys.size).foldl (commitStep o) b).get a.keys[j]!).lamports
              = if a.writable.getD j false = true then (o.after[j]!).lamports
                else (b.get a.keys[j]!).lamports) := by
          intro j hj
          have := foldl_put_lamports o (hkeys ▸ hdup) (by rw [hkeys]; exact hsz)
            (List.range o.keys.size) b List.nodup_range (fun i hi => List.mem_range.mp hi) j (hkeys ▸ hj)
          rw [hkeys, hwr] at this
          simp only [List.mem_range, hj, true_and] at this
          exact this
        rw [hkeys]
        unfold lamportsAt
        rw [sumTo_congr hper]
        unfold sumTo
        rw [sum_map_ite, ← hsum, ← sum_map_ite]
        congr 1
        apply List.map_congr_left
        intro j hj
        have hjlt := List.mem_range.mp hj
        by_cases hj0 : j = 0
        · subst hj0; simp [hw0]
        · by_cases hw : a.writable.getD j false = true
          · simp [hw, hj0, hheld j hjlt]
          · simp [hw, hj0]
    rw [key, hsf, hpf, hsf', hpf']
    have := sum_map_update (List.range a.keys.size) List.nodup_range 0 (List.mem_range.mpr hpos)
      (fun j => (b.get a.keys[j]!).lamports) l
    unfold lamportsAt sumTo
    omega

end SlotBank

end Svm
