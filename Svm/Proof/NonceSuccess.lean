import Svm.Proof.TxnExecution
import Svm.Proof.Exec.Nonce
import Svm.Proof.Foreign

/-!
# A successful transaction spends its durable nonce

`SlotBank.nonce_txn_spent`: after a transaction that was admitted on a
durable nonce and succeeded is committed, its nonce account no longer
holds the nonce, so the transaction is not admitted on it again
(`nonce_not_reused_after_success`).  Together with
`failed_nonce_txn_spent` this covers every included nonce transaction
(`nonce_spent`, `nonce_txn_rejected_after`).

## Not proved: the nonce stays spent

These theorems stop at the transaction's own commit.  They do not say that
the nonce account still does not hold the nonce after *other* transactions
and blocks have run, so "a nonce transaction is never executed twice" is
not a theorem over a chain.  What is missing, in order:

1. Any other transaction keeps the account `NonceGone old` through execution and
   commit, provided the durable nonce of the newest blockhash is not `old`.
   `nonceKept_inv` already carries `NonceGone` through the instructions of any
   transaction; new is the commit: untouched if the account is not in the
   transaction or the transaction is rejected, what execution returned if
   it succeeds, and on failure the rollback, which stores the fee payer
   (lamports only) and the transaction's own nonce account (advanced), either
   of which may be the account in question.
2. The steps of a block keep it: slot preparation, fee settlement, the
   incinerator, finalize and the footer store accounts, and each needs a
   lemma that what it writes is no nonce state holding `old` (lamports only,
   or not system-owned, or too short).
3. Induction over the chain, as in `no_double_execution`, concluding that
   the transaction is rejected at every later point.

The final statement would assume that no later blockhash equals `old` or
has `old` as its durable nonce (hash collisions otherwise), stay within an
epoch, and carry the hypotheses of `nonce_txn_spent` for every later
transaction.  One of those should be removed first: that the native loader
is not among a transaction's accounts.  It is harmless for the transaction
the theorem is about, but over a chain it would be an assumption about
transactions anyone can send; removing it means showing that no code runs
for the native loader's key.
-/

namespace Svm

theorem executeAdmitted_no_instr_error {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    (run : executeAdmitted bank tx a = o) (ok : o.error = none) :
    (a.execution bank tx o.feePayerLamports).2.2.1 = none := by
  unfold executeAdmitted at run
  simp only [] at run
  split at run
  · split at run <;> subst o <;> contradiction
  · split at run
    · subst o; contradiction
    · split at run
      · subst o; contradiction
      · rename_i hnone
        split at run
        · subst o; contradiction
        · subst o; exact hnone

/-- A transaction that succeeded ran all its instructions without error. -/
theorem executeTxn_no_instr_error {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    (ha : admitTxn bank tx = .ok a) (run : executeTxn bank tx = o) (ok : o.error = none) :
    (a.execution bank tx o.feePayerLamports).2.2.1 = none := by
  unfold executeTxn at run
  simp only [ha] at run
  split at run
  · subst o; simp at ok
  · subst o
    exact executeAdmitted_no_instr_error (o := executeAdmitted bank tx a) rfl ok

/-- What a stored nonce means in bytes. -/
theorem storedNonce_bytes {acct : Account} {auth : Pubkey} {v : ByteArray}
    (h : storedNonce acct = some (auth, v)) :
    acct.owner = Pubkey.systemProgram ∧ 80 ≤ acct.data.size ∧ loadLE acct.data 0 4 = 1 ∧
      loadLE acct.data 4 4 = 1 ∧ v = acct.data.extract 40 72 := by
  have hv := storedNonce_value h
  unfold storedNonce at h
  simp only [] at h
  split at h
  · simp at h
  rename_i h1
  split at h
  · simp at h
  rename_i h2
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, ne_eq, Decidable.not_not] at h1 h2
  exact ⟨h1.2, h2.1.1, h2.1.2, h2.2, hv⟩

/-- An account that is `NonceGone old` does not hold `old` as its stored nonce. -/
theorem NonceGone.not_stored {old : ByteArray} {acct : Account} (h : NonceGone old acct) (auth : Pubkey) :
    storedNonce acct ≠ some (auth, old) := by
  intro hs
  obtain ⟨ho, h80, hv, hk, hval⟩ := storedNonce_bytes hs
  exact (h ho h80 hk (by rw [hv]; decide)).2 hval.symm

theorem sysvarInstructions_reserved : Pubkey.sysvarInstructions ∈ reservedKeys := by decide

namespace SlotBank

/-- Execution of a transaction admitted on a durable nonce that ran without
error or modelling gap leaves the nonce account `NonceGone`: not holding the
nonce. -/
theorem execution_nonce (b : SlotBank) (tx : Txn) (a : Admitted) (n : NonceInfo) (fee : Nat)
    (ha : admitTxn b.toBank tx = .ok a) (hn : a.nonce = some n)
    (hv : b.features.active .virtual_address_space_adjustments = false)
    (hnat : Pubkey.nativeLoader ∉ a.keys)
    (hsys : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (hq : b.blockhashQueue.back?.isSome = true)
    (hsize : (System.durableNonce (b.blockhashQueue.back?.getD (ByteArray.empty, 0)).1).size = 32)
    (hok : (a.execution b.toBank tx fee).2.2.1 = none)
    (hmod : (a.execution b.toBank tx fee).2.2.2 = none) :
    ∀ acct, (a.execution b.toBank tx fee).1.accounts[n.index]? = some acct →
      NonceGone tx.recentBlockhash acct := by
  obtain ⟨⟨lookedUp, hkeys⟩, hbefore, hage, hnodup, _⟩ := admitTxn_ok ha
  rw [hn] at hage
  have huse := checkAge_nonce hage
  obtain ⟨ix, hix, hacc, hprogKey, hdsz, htag, hw⟩ := nonceUse_shape huse
  obtain ⟨_, _, _, _, hlt, _, hnext⟩ := nonceUse_some huse
  -- The newest blockhash, with either default.
  obtain ⟨last, hlast⟩ := Option.isSome_iff_exists.mp hq
  have hlastE : b.toBank.blockhashQueue.back?.getD (ByteArray.empty, 0) = last := by
    show b.blockhashQueue.back?.getD _ = _; rw [hlast]; rfl
  have hlastZ : b.toBank.blockhashQueue.back?.getD (ByteArray.mk (Array.replicate 32 0), 0) = last := by
    show b.blockhashQueue.back?.getD _ = _; rw [hlast]; rfl
  -- The system program's key and account in the transaction.
  have hpk : a.keys[ix.programIdx]? = some Pubkey.systemProgram := by
    have hl : ix.programIdx < tx.staticKeys.size := (Array.getElem?_eq_some_iff.mp hprogKey).choose
    rw [hkeys, Array.getElem?_append_left hl]; exact hprogKey
  have hsn : SystemNative (a.instructionContext tx fee) := by
    intro i prog hk hp
    rw [Admitted.instructionContext_slot ha fee (i := i) (key := Pubkey.systemProgram) hk] at hp
    simp only [system_ne_sysvarInstructions, ite_false, Option.some.injEq] at hp
    rw [← hp]
    split <;> exact hsys
  have hprog := Admitted.instructionContext_slot ha fee hpk
  have hidx : a.keys[n.index]? ≠ some Pubkey.sysvarInstructions := by
    intro hk
    have := admitted_reserved ha hk sysvarInstructions_reserved
    simp [Array.getD_eq_getD_getElem?, this] at hw
  have hfuel : tx.instrs.size = (tx.instrs.size - 1) + 1 := by
    have := (Array.getElem?_eq_some_iff.mp hix).choose
    omega
  unfold Admitted.execution at hok hmod ⊢
  simp only [] at hok hmod ⊢
  rw [hfuel] at hok hmod ⊢
  exact runInstructions_nonce (old := tx.recentBlockhash) _ tx a.writable _ a.budget.unitLimit _
    (ix := ix) (idx := n.index) hv hix hacc hpk hprog hdsz htag rfl hsn hnat hidx
    (by show System.durableNonce (b.toBank.blockhashQueue.back?.getD _).1 ≠ _
        rw [hlastZ, ← hlastE]; exact hnext)
    (by show (System.durableNonce (b.toBank.blockhashQueue.back?.getD _).1).size = 32
        rw [hlastZ, ← hlastE]; exact hsize)
    hok hmod

/-- **A successful transaction spends its durable nonce.**  After a
transaction that was admitted on a durable nonce and succeeded is
committed, its nonce account does not hold the nonce any more, whatever the
transaction's other instructions did.

Hypotheses: `virtual_address_space_adjustments` is not active; the native
loader is not one of the transaction's accounts and the system program's
account is owned by it (so the system program's key runs the builtin); the
blockhash queue is not empty; a SHA-256 digest has 32 bytes; execution met
no modelling gap. -/
theorem nonce_txn_spent (b : SlotBank) (tx : Txn) (a : Admitted) (n : NonceInfo) (key : Pubkey)
    (o : TxnOutcome) (ho : executeTxn b.toBank tx = o)
    (ha : admitTxn b.toBank tx = .ok a) (hn : a.nonce = some n)
    (hkey : tx.staticKeys[n.index]? = some key)
    (herr : o.error = none) (hgap : o.unmodelled = none)
    (hv : b.features.active .virtual_address_space_adjustments = false)
    (hnat : Pubkey.nativeLoader ∉ a.keys)
    (hsys : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (hq : b.blockhashQueue.back?.isSome = true)
    (hsize : (System.durableNonce (b.blockhashQueue.back?.getD (ByteArray.empty, 0)).1).size = 32) :
    NonceSpent tx (((b.commit tx o).account key).getD emptyAccount) := by
  obtain ⟨a', ha', suc⟩ := executeTxn_success ho herr
  rw [ha] at ha'
  cases ha'
  obtain ⟨⟨lookedUp, hkeys⟩, hbefore, hage, hnodup, _⟩ := admitTxn_ok ha
  rw [hn] at hage
  have huse := checkAge_nonce hage
  obtain ⟨_, _, _, _, _, _, hw⟩ := nonceUse_shape huse
  obtain ⟨_, _, _, _, hlt, _, _⟩ := nonceUse_some huse
  have hng := execution_nonce b tx a n o.feePayerLamports ha hn hv hnat hsys hq hsize
    (executeTxn_no_instr_error ha ho herr) (suc.modeled ▸ hgap)
  -- The nonce account among the transaction's keys.
  have hk : a.keys[n.index]? = some key := by
    rw [hkeys, Array.getElem?_append_left hlt]; exact hkey
  have hidxlt : n.index < a.keys.size := (Array.getElem?_eq_some_iff.mp hk).choose
  have hsz : o.after.size = a.keys.size := by
    rw [suc.after]
    unfold Admitted.execution
    simp only []
    rw [runInstructions_size]
    simp [Admitted.instructionContext, hbefore]
  -- What commit stored for it: what execution returned, since it is writable.
  have hat := commit_success_at b tx o suc.executed herr (suc.keys ▸ admitted_keys_nodup ha)
    (show o.keys[n.index]? = some key by rw [suc.keys]; exact hk)
  have haft : o.after[n.index]? = some o.after[n.index]! := by
    have : n.index < o.after.size := by rw [hsz]; exact hidxlt
    simp [this]
  have hwr : o.writable[n.index]? = some true := by
    rw [suc.writable]
    cases hx : a.writable[n.index]? with
    | none => simp [Array.getD_eq_getD_getElem?, hx] at hw
    | some w => simpa [Array.getD_eq_getD_getElem?, hx] using hw
  rw [hat]
  simp only [TxnOutcome.storedAt, haft, hwr, Account.stored?]
  intro auth
  split
  · simp [storedNonce, emptyAccount]
  · have hafter : (a.execution b.toBank tx o.feePayerLamports).1.accounts[n.index]? = some o.after[n.index]! := by
      rw [← suc.after]; exact haft
    exact (hng _ hafter).not_stored auth

/-- A transaction that was admitted on a durable nonce and succeeded is
not admitted on that nonce again. -/
theorem nonce_not_reused_after_success (b : SlotBank) (tx : Txn) (a a' : Admitted) (n : NonceInfo)
    (key : Pubkey) (o : TxnOutcome) (ho : executeTxn b.toBank tx = o)
    (ha : admitTxn b.toBank tx = .ok a) (hn : a.nonce = some n)
    (hkey : tx.staticKeys[n.index]? = some key)
    (herr : o.error = none) (hgap : o.unmodelled = none)
    (hv : b.features.active .virtual_address_space_adjustments = false)
    (hnat : Pubkey.nativeLoader ∉ a.keys)
    (hsys : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (hq : b.blockhashQueue.back?.isSome = true)
    (hsize : (System.durableNonce (b.blockhashQueue.back?.getD (ByteArray.empty, 0)).1).size = 32)
    (ha' : admitTxn (b.commit tx o).toBank tx = .ok a') :
    a'.nonce = none :=
  nonce_single_use (bank' := (b.commit tx o).toBank) ha hn hkey
    (nonce_txn_spent b tx a n key o ho ha hn hkey herr hgap hv hnat hsys hq hsize) ha'

/-! ## Every included nonce transaction -/

end SlotBank

/-- A nonce is used only when the blockhash is not recent. -/
theorem checkAge_some_not_recent {bank : Bank} {tx : Txn} {keys : Array Pubkey} {writable : Array Bool}
    {accounts : Array Account} {n : NonceInfo}
    (h : checkAge bank tx keys writable accounts = .ok (some n)) :
    recentIn bank.blockhashQueue tx = false := by
  unfold checkAge at h
  unfold recentIn
  simp only [] at h
  split at h
  · simp at h
  · rename_i hc
    simpa using hc

/-- A transaction admitted on a nonce is never included without effect and
without fee. -/
theorem executeAdmitted_noop_nonce {bank : Bank} {tx : Txn} {a : Admitted}
    (hbase : a.base.stage = .rejected) (h : (executeAdmitted bank tx a).stage = .noop) :
    a.nonce = none := by
  unfold executeAdmitted at h
  simp only [] at h
  repeat' split at h
  all_goals first
    | (simp [hbase] at h; done)
    | (rename_i hc
       simp only [Bool.and_eq_true] at hc
       exact Option.isNone_iff_eq_none.mp hc.2)

/-- The stage of a transaction that is not rejected is that of its
execution. -/
theorem executeTxn_stage {bank : Bank} {tx : Txn} {a : Admitted} (ha : admitTxn bank tx = .ok a)
    (hs : (executeTxn bank tx).stage ≠ .rejected) :
    (executeTxn bank tx).stage = (executeAdmitted bank tx a).stage := by
  unfold executeTxn at hs ⊢
  simp only [ha] at hs ⊢
  split
  · rename_i hc; simp [hc] at hs
  · rfl

namespace SlotBank

/-- **An included transaction spends its durable nonce.**  Whether it
succeeded or failed: after any transaction that was admitted on a durable
nonce is committed, its nonce account does not hold the nonce any more.
Hypotheses as for `nonce_txn_spent`. -/
theorem nonce_spent (b : SlotBank) (tx : Txn) (a : Admitted) (n : NonceInfo) (key : Pubkey)
    (ha : admitTxn b.toBank tx = .ok a) (hn : a.nonce = some n)
    (hkey : tx.staticKeys[n.index]? = some key)
    (hs : (executeTxn b.toBank tx).stage ≠ .rejected)
    (hgap : (executeTxn b.toBank tx).unmodelled = none)
    (hv : b.features.active .virtual_address_space_adjustments = false)
    (hnat : Pubkey.nativeLoader ∉ a.keys)
    (hsys : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (hq : b.blockhashQueue.back?.isSome = true)
    (hsize : (System.durableNonce (b.blockhashQueue.back?.getD (ByteArray.empty, 0)).1).size = 32) :
    NonceSpent tx (((b.commit tx (executeTxn b.toBank tx)).account key).getD emptyAccount) := by
  by_cases herr : (executeTxn b.toBank tx).error = none
  · exact nonce_txn_spent b tx a n key _ rfl ha hn hkey herr hgap hv hnat hsys hq hsize
  · have hbase := (admitTxn_ok ha).2.2.2.2
    have hstage := executeTxn_stage ha hs
    apply failed_nonce_txn_spent b tx a n key _ rfl ha hn hkey hsize
    · cases hst : (executeTxn b.toBank tx).stage with
      | rejected => exact absurd hst hs
      | noop =>
        have := executeAdmitted_noop_nonce (by rw [hbase]) (hstage ▸ hst)
        rw [hn] at this; cases this
      | feesOnly => exact Or.inl rfl
      | executed => exact Or.inr rfl
    · cases he : (executeTxn b.toBank tx).error with
      | none => exact absurd he herr
      | some e => rfl

/-- **A nonce transaction is not included twice in a row.**  Right after a
transaction that was admitted on a durable nonce is committed, the same
transaction is rejected: its blockhash is still not recent, and its nonce
is spent. -/
theorem nonce_txn_rejected_after (b : SlotBank) (tx : Txn) (a : Admitted) (n : NonceInfo) (key : Pubkey)
    (ha : admitTxn b.toBank tx = .ok a) (hn : a.nonce = some n)
    (hkey : tx.staticKeys[n.index]? = some key)
    (hs : (executeTxn b.toBank tx).stage ≠ .rejected)
    (hgap : (executeTxn b.toBank tx).unmodelled = none)
    (hv : b.features.active .virtual_address_space_adjustments = false)
    (hnat : Pubkey.nativeLoader ∉ a.keys)
    (hsys : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (hq : b.blockhashQueue.back?.isSome = true)
    (hsize : (System.durableNonce (b.blockhashQueue.back?.getD (ByteArray.empty, 0)).1).size = 32) :
    (executeTxn (b.commit tx (executeTxn b.toBank tx)).toBank tx).stage = .rejected := by
  apply Classical.byContradiction
  intro hs'
  obtain ⟨a', ha', _⟩ := executeTxn_admitted rfl hs'
  have hspent := nonce_spent b tx a n key ha hn hkey hs hgap hv hnat hsys hq hsize
  have hnone : a'.nonce = none :=
    nonce_single_use (bank' := (b.commit tx (executeTxn b.toBank tx)).toBank) ha hn hkey hspent ha'
  -- Without a nonce the blockhash would have to be recent, and it is not.
  have hage' := (admitTxn_ok ha').2.2.1
  rw [hnone] at hage'
  have hrec := checkAge_none.mp hage'
  have hage := (admitTxn_ok ha).2.2.1
  rw [hn] at hage
  have hnot := checkAge_some_not_recent hage
  have hqeq : (b.commit tx (executeTxn b.toBank tx)).toBank.blockhashQueue = b.toBank.blockhashQueue :=
    commit_blockhashQueue b tx _
  rw [hqeq, hnot] at hrec
  cases hrec

end SlotBank

end Svm
