import Svm.Proof.Conservation

/-!
# No transaction is executed twice

A transaction that was committed is recorded in the bank's status cache
under the blockhash it names.  As long as the bank keeps that record, the
transaction is rejected if it comes again; the record is dropped only when
the blockhash leaves the blockhash queue, after which the transaction is
too old.  The only other way in is a durable nonce (`Svm/Proof/Nonce.lean`).
-/

namespace Svm

/-- The blockhash a transaction names is recent enough in this queue. -/
def recentIn (q : Array (ByteArray × Nat)) (tx : Txn) : Bool :=
  ((q.reverse.findIdx? (·.1 = tx.recentBlockhash)).map (decide <| · ≤ maxBlockhashAge)).getD false

/-- The age check accepts without a nonce exactly when the blockhash is
recent. -/
theorem checkAge_none {bank : Bank} {tx : Txn} {keys : Array Pubkey} {writable : Array Bool}
    {accounts : Array Account} :
    checkAge bank tx keys writable accounts = .ok none ↔ recentIn bank.blockhashQueue tx = true := by
  unfold checkAge recentIn
  simp only []
  constructor
  · intro h
    split at h
    · assumption
    · split at h <;> simp at h
  · intro h
    simp [h]

/-- A transaction that is not rejected was admitted, and its outcome
carries the nonce found at admission. -/
theorem executeTxn_admitted {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (ho : executeTxn bank tx = o) (hs : o.stage ≠ .rejected) :
    ∃ a, admitTxn bank tx = .ok a ∧ o.nonce = a.nonce := by
  unfold executeTxn at ho
  cases ha : admitTxn bank tx with
  | error e => simp only [ha] at ho; subst ho; simp at hs
  | ok a =>
    refine ⟨a, rfl, ?_⟩
    simp only [ha] at ho
    split at ho
    · subst ho; simp at hs
    · subst ho
      simp only [] at hs ⊢
      simp [hs]

namespace SlotBank

theorem foldl_put_queue (o : TxnOutcome) :
    ∀ (l : List Nat) (b : SlotBank),
      (l.foldl (fun b i =>
        match o.keys[i]?, o.after[i]?, o.writable[i]? with
        | some k, some a, some true => b.put k a
        | _, _, _ => b) b).blockhashQueue = b.blockhashQueue := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons i rest ih => intro b; rw [List.foldl_cons, ih]; split <;> rfl

theorem commitAccounts_blockhashQueue (b : SlotBank) (n : Nat) (o : TxnOutcome) :
    (b.commitAccounts n o).blockhashQueue = b.blockhashQueue := by
  unfold commitAccounts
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

/-- Running more transactions keeps a recorded transaction recorded and the
blockhash queue as it is. -/
theorem executeBlockTxns_keeps (tx : Txn) :
    ∀ (txs : List Txn) (b : SlotBank), b.isProcessed tx = true →
      (executeBlockTxns b txs).1.isProcessed tx = true ∧
      (executeBlockTxns b txs).1.blockhashQueue = b.blockhashQueue := by
  intro txs
  induction txs with
  | nil => intro b h; exact ⟨h, rfl⟩
  | cons t rest ih =>
    intro b h
    unfold executeBlockTxns
    simp only []
    have h' := commit_isProcessed_of b tx t (executeTxn b.toBank t) h
    obtain ⟨h1, h2⟩ := ih (b.commit t (executeTxn b.toBank t)) h'
    exact ⟨h1, by rw [h2, commit_blockhashQueue]⟩

/-- **No replay within a block.**  Once a transaction without a durable
nonce has been committed, the same transaction is rejected wherever it
comes again in the block. -/
theorem no_replay_in_block (b : SlotBank) (tx : Txn) (o : TxnOutcome) (later : List Txn)
    (ho : executeTxn b.toBank tx = o) (hs : o.stage ≠ .rejected) (hn : o.nonce = none)
    (hcost : (b.commit tx o).costExceeded = false) :
    (executeTxn (executeBlockTxns (b.commit tx o) later).1.toBank tx).stage = .rejected := by
  -- The transaction was admitted on a recent blockhash.
  obtain ⟨a, ha, hna⟩ := executeTxn_admitted ho hs
  obtain ⟨_, _, hage, _, _⟩ := admitTxn_ok ha
  rw [← hna, hn] at hage
  have hrecent : recentIn b.blockhashQueue tx = true := checkAge_none.mp hage
  -- It is recorded, and stays so.
  have hrec : (b.commit tx o).isProcessed tx = true := by
    rcases commit_isProcessed b tx o hs hn with h | h
    · exact h
    · rw [hcost] at h; exact absurd h (by simp)
  obtain ⟨hkept, hq⟩ := executeBlockTxns_keeps tx later (b.commit tx o) hrec
  rw [commit_blockhashQueue] at hq
  -- So it is rejected, since it cannot be admitted on a nonce.
  apply Classical.byContradiction
  intro hne
  obtain ⟨a', ha', hn'⟩ := replay_rejected _ tx hkept hne
  obtain ⟨_, _, hage', _, _⟩ := admitTxn_ok ha'
  cases hnn : a'.nonce with
  | none => rw [hnn] at hn'; simp at hn'
  | some n' =>
    rw [hnn] at hage'
    have : checkAge (executeBlockTxns (b.commit tx o) later).1.toBank tx a'.keys a'.writable a'.before
        = .ok none := checkAge_none.mpr (by show recentIn (executeBlockTxns (b.commit tx o) later).1.blockhashQueue tx = true; rw [hq]; exact hrecent)
    rw [this] at hage'
    simp at hage'

/-! ## Across blocks -/

/-- The status cache and the blockhash queue are the same in both banks. -/
def SameCache (b b' : SlotBank) : Prop :=
  b'.processed = b.processed ∧ b'.blockhashQueue = b.blockhashQueue

theorem SameCache.refl (b : SlotBank) : SameCache b b := ⟨rfl, rfl⟩
theorem SameCache.trans {a b c : SlotBank} (h1 : SameCache a b) (h2 : SameCache b c) : SameCache a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem put_same (b : SlotBank) (k : Pubkey) (a : Account) : SameCache b (b.put k a) := ⟨rfl, rfl⟩
theorem putTracked_same (b : SlotBank) (k : Pubkey) (a : Account) : SameCache b (b.putTracked k a) := ⟨rfl, rfl⟩
theorem setSysvar_same (b : SlotBank) (k : Pubkey) (d : ByteArray) : SameCache b (b.setSysvar k d) := ⟨rfl, rfl⟩

theorem deriveFeeRate_same (b : SlotBank) : SameCache b b.deriveFeeRate := by
  unfold deriveFeeRate
  simp only []
  split <;> exact ⟨rfl, rfl⟩

/-- Closes `SameCache b b'` from `h : f b = some b'` when `f` only stores
accounts and updates other fields. -/
macro "same_cache " h:ident : tactic => `(tactic| (
  simp only [bind, Option.bind, pure] at $h:ident
  iterate 10 (all_goals (try (dsimp only at $h:ident)); all_goals (try (split at $h:ident)))
  all_goals (try (dsimp only at $h:ident))
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at $h:ident))
  all_goals (try subst $h:ident)
  iterate 6 (all_goals (try split))
  all_goals (first | exact ⟨rfl, rfl⟩ | skip)))

theorem updateClock_same {b b' : SlotBank} (h : b.updateClock = some b') : SameCache b b' := by
  unfold updateClock at h
  same_cache h

theorem updateSlotHashes_same {b b' : SlotBank} (h : b.updateSlotHashes = some b') : SameCache b b' := by
  unfold updateSlotHashes at h
  same_cache h

theorem updateLastRestartSlot_same (b : SlotBank) : SameCache b b.updateLastRestartSlot := by
  unfold updateLastRestartSlot
  simp only []
  split
  · exact SameCache.refl b
  · exact setSysvar_same ..

theorem prepare_same {b b' : SlotBank} (h : b.prepare = some b') : SameCache b b' := by
  unfold prepare at h
  simp only [bind, Option.bind, pure] at h
  split at h
  · simp at h
  · rename_i b1 h1
    dsimp only at h
    split at h
    · simp at h
    · rename_i b2 h2
      simp only [Option.some.injEq] at h
      subst h
      exact ((deriveFeeRate_same b).trans (updateClock_same h1)).trans
        ((updateSlotHashes_same h2).trans (updateLastRestartSlot_same b2))

theorem updateSlotHistory_same {b b' : SlotBank} (h : b.updateSlotHistory = some b') : SameCache b b' := by
  unfold updateSlotHistory at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨a, _, rfl⟩ := h
  exact putTracked_same ..

theorem depositToIdentity_same {b b' : SlotBank} {k : Pubkey} {fee : Nat}
    (h : b.depositToIdentity k fee = some b') : SameCache b b' := by
  unfold depositToIdentity at h
  same_cache h

theorem depositToCollector_same {b b' : SlotBank} {l : VoteStake} {fee : Nat}
    (h : b.depositToCollector l fee = some b') : SameCache b b' := by
  unfold depositToCollector at h
  same_cache h

theorem depositToDelegators_same {b b' : SlotBank} {k : Pubkey} {fee : Nat}
    (h : b.depositToDelegators k fee = some b') : SameCache b b' := by
  unfold depositToDelegators at h
  same_cache h

theorem burnIncinerator_same (b : SlotBank) : SameCache b b.burnIncinerator := by
  unfold burnIncinerator
  split
  · exact putTracked_same ..
  · exact SameCache.refl b

theorem getD_same {b x : SlotBank} {r : Option SlotBank} (hx : SameCache b x)
    (hr : ∀ b', r = some b' → SameCache x b') : SameCache b (r.getD x) := by
  cases r with
  | none => exact hx
  | some y => exact hx.trans (hr y rfl)

theorem settleFees_same {b b' : SlotBank} (h : b.settleFees = some b') : SameCache b b' := by
  unfold settleFees at h
  simp only [bind, Option.bind, pure] at h
  try dsimp only at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  · split at h
    · simp at h
    · try dsimp only at h
      simp only [Option.some.injEq] at h
      subst h
      repeat' first
        | exact ⟨rfl, rfl⟩
        | split
        | apply getD_same
        | (intro b' hdep
           first
             | exact depositToDelegators_same hdep
             | exact depositToCollector_same hdep
             | exact depositToIdentity_same hdep
             | (split at hdep <;> first | exact depositToCollector_same hdep | exact depositToIdentity_same hdep))

/-- The transaction cannot come again as an ordinary transaction: the bank
has it recorded, or the blockhash it names is no longer in the queue. -/
def Guarded (b : SlotBank) (tx : Txn) : Prop :=
  b.isProcessed tx = true ∨ b.blockhashQueue.any (·.1 = tx.recentBlockhash) = false

theorem Guarded.of_same {b b' : SlotBank} {tx : Txn} (h : Guarded b tx) (hs : SameCache b b') :
    Guarded b' tx := by
  unfold Guarded isProcessed at *
  rw [hs.1, hs.2]; exact h

/-- A guarded transaction is rejected, unless it is admitted on a durable
nonce. -/
theorem Guarded.rejects {b : SlotBank} {tx : Txn} (h : Guarded b tx)
    (hs : (executeTxn b.toBank tx).stage ≠ .rejected) :
    ∃ a n, admitTxn b.toBank tx = .ok a ∧ a.nonce = some n := by
  rcases h with h | h
  · obtain ⟨a, ha, hn⟩ := replay_rejected b tx h hs
    cases hnn : a.nonce with
    | none => rw [hnn] at hn; simp at hn
    | some n => exact ⟨a, n, ha, hnn⟩
  · obtain ⟨a, ha, _⟩ := executeTxn_admitted rfl hs
    obtain ⟨_, _, hage, _, _⟩ := admitTxn_ok ha
    cases hnn : a.nonce with
    | some n => exact ⟨a, n, ha, hnn⟩
    | none =>
      rw [hnn] at hage
      have hrec := checkAge_none.mp hage
      -- Recent means present in the queue.
      exfalso
      unfold recentIn at hrec
      have hq : (b.toBank.blockhashQueue.reverse.findIdx? (·.1 = tx.recentBlockhash)) = none := by
        rw [Array.findIdx?_eq_none_iff]
        intro x hx
        have hx' : x ∈ b.blockhashQueue := by simpa [toBank] using hx
        have := Array.any_eq_false.mp h
        simpa using (Array.any_eq_false'.mp h) x hx'
      rw [hq] at hrec
      simp at hrec

/-- Committing any transaction keeps a guarded transaction guarded. -/
theorem Guarded.commit {b : SlotBank} {tx : Txn} (h : Guarded b tx) (t : Txn) (o : TxnOutcome) :
    Guarded (b.commit t o) tx := by
  rcases h with h | h
  · exact Or.inl (commit_isProcessed_of b tx t o h)
  · exact Or.inr (by rw [commit_blockhashQueue]; exact h)

/-- Registering a new blockhash keeps a guarded transaction guarded, as
long as the new hash is not the one the transaction names. -/
theorem Guarded.updateRecentBlockhashes {b : SlotBank} {tx : Txn} (h : Guarded b tx)
    (blockhash : ByteArray) (hne : blockhash ≠ tx.recentBlockhash) :
    Guarded (b.updateRecentBlockhashes blockhash) tx := by
  unfold SlotBank.updateRecentBlockhashes
  simp only []
  apply Guarded.of_same (b := { b with
      blockhashQueue := (if b.blockhashQueue.size ≥ blockhashQueueMax then
          b.blockhashQueue.extract 1 b.blockhashQueue.size else b.blockhashQueue).push
            (blockhash, b.lamportsPerSignature)
      processed := b.processed.filter fun (h, _) =>
        ((if b.blockhashQueue.size ≥ blockhashQueueMax then
          b.blockhashQueue.extract 1 b.blockhashQueue.size else b.blockhashQueue).push
            (blockhash, b.lamportsPerSignature)).any (·.1 = h) })
  · -- The queue after the update, `q'`.
    generalize hq' : ((if b.blockhashQueue.size ≥ blockhashQueueMax then
          b.blockhashQueue.extract 1 b.blockhashQueue.size else b.blockhashQueue).push
            (blockhash, b.lamportsPerSignature)) = q'
    by_cases hin : q'.any (·.1 = tx.recentBlockhash) = true
    · -- The hash is still there: it was there before, so the record is kept.
      rcases h with h | h
      · left
        unfold isProcessed at h ⊢
        simp only [List.any_filter]
        rw [List.any_eq_true] at h ⊢
        obtain ⟨p, hp, hpp⟩ := h
        refine ⟨p, hp, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpp ⊢
        refine ⟨?_, hpp⟩
        rw [hpp.1]; exact hin
      · exfalso
        rw [← hq'] at hin
        rw [Array.any_eq_true'] at hin
        obtain ⟨x, hx, hxx⟩ := hin
        rw [Array.mem_push] at hx
        rcases hx with hx | hx
        · have hmem : x ∈ b.blockhashQueue := by
            split at hx
            · obtain ⟨k, _, hk⟩ := Array.mem_extract_iff_getElem.mp hx
              exact hk ▸ Array.getElem_mem _
            · exact hx
          have := (Array.any_eq_false'.mp h) x hmem
          simp at this hxx
          exact this hxx
        · subst hx
          simp at hxx
          exact hne hxx
    · right
      simpa using hin
  · exact ⟨rfl, rfl⟩

theorem Guarded.finalize {b b' : SlotBank} {tx : Txn} {blockhash hash : ByteArray} (h : Guarded b tx)
    (hne : blockhash ≠ tx.recentBlockhash) (hf : b.finalize blockhash = some (b', hash)) :
    Guarded b' tx := by
  unfold SlotBank.finalize at hf
  simp only [bind, Option.bind, pure] at hf
  have h0 : Guarded (if b.slot ≠ 0 then b.updateRecentBlockhashes blockhash else b) tx := by
    split
    · exact h.updateRecentBlockhashes blockhash hne
    · exact h
  split at hf
  · simp at hf
  · rename_i b1 h1
    dsimp only at hf
    split at hf
    · simp at hf
    · rename_i b2 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, _⟩ := hf
      exact ((h0.of_same (updateSlotHistory_same h1)).of_same (settleFees_same h2)).of_same
        (burnIncinerator_same b2)

/-- Running transactions keeps a guarded transaction guarded, and every
copy of it among them is rejected or admitted on a durable nonce. -/
theorem Guarded.executeBlockTxns {tx : Txn} :
    ∀ (txs : List Txn) (b : SlotBank), Guarded b tx → Guarded (executeBlockTxns b txs).1 tx := by
  intro txs
  induction txs with
  | nil => intro b h; exact h
  | cons t rest ih =>
    intro b h
    unfold Svm.executeBlockTxns
    simp only []
    exact ih _ (h.commit t _)

theorem Guarded.child {b : SlotBank} {tx : Txn} (h : Guarded b tx) (bankHash : ByteArray) (slot : Nat) :
    Guarded (b.child bankHash slot) tx :=
  h.of_same ⟨rfl, rfl⟩

/-- A block whose hash is not the one the transaction names keeps the
transaction guarded. -/
theorem Guarded.executeBlock {b : SlotBank} {tx : Txn} {blk : Block} {o : BlockOutcome}
    (h : Guarded b tx) (hne : blk.blockhash ≠ tx.recentBlockhash) (ho : executeBlock b blk = some o) :
    Guarded o.bank tx := by
  unfold Svm.executeBlock at ho
  simp only [bind, Option.bind, pure] at ho
  split at ho
  · simp at ho
  · rename_i b1 h1
    dsimp only at ho
    split at ho
    · simp at ho
    · rename_i r hr
      simp only [Option.some.injEq] at ho
      subst ho
      exact ((h.of_same (prepare_same h1)).executeBlockTxns blk.txns).finalize hne hr

/-- Committing a transaction without a durable nonce guards it. -/
theorem Guarded.of_commit (b : SlotBank) (tx : Txn) (o : TxnOutcome)
    (hs : o.stage ≠ .rejected) (hn : o.nonce = none)
    (hcost : (b.commit tx o).costExceeded = false) : Guarded (b.commit tx o) tx := by
  rcases commit_isProcessed b tx o hs hn with h | h
  · exact Or.inl h
  · rw [hcost] at h; exact absurd h (by simp)

/-- A guarded transaction that is not rejected ran on a durable nonce. -/
theorem Guarded.nonce {b : SlotBank} {tx : Txn} (h : Guarded b tx)
    (hs : (executeTxn b.toBank tx).stage ≠ .rejected) :
    (executeTxn b.toBank tx).nonce.isSome = true := by
  obtain ⟨a, n, ha, hn⟩ := h.rejects hs
  rw [(executeTxn_nonce_shape ha hn).2.2 hs]; rfl

/-- On a bank that guards `tx`, every copy of `tx` among the transactions
run is rejected or runs on a durable nonce. -/
theorem Guarded.copies {tx : Txn} :
    ∀ (txs : List Txn) (b : SlotBank), Guarded b tx →
      ∀ (i : Nat) (o : TxnOutcome), txs[i]? = some tx → (Svm.executeBlockTxns b txs).2[i]? = some o →
        o.stage ≠ .rejected → o.nonce.isSome = true := by
  intro txs
  induction txs with
  | nil => intro b _ i o hi; simp at hi
  | cons t rest ih =>
    intro b h i o hi ho hs
    unfold Svm.executeBlockTxns at ho
    simp only [] at ho
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ho
      subst hi ho
      exact h.nonce hs
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi ho
      exact ih _ (h.commit t _) j o hi ho hs

/-- There is one outcome per transaction. -/
theorem executeBlockTxns_length :
    ∀ (txs : List Txn) (b : SlotBank), (Svm.executeBlockTxns b txs).2.length = txs.length := by
  intro txs
  induction txs with
  | nil => intro b; rfl
  | cons t rest ih =>
    intro b
    unfold Svm.executeBlockTxns
    simp only [List.length_cons, ih]

/-- In a valid block built on a bank that guards `tx`, every copy of `tx`
ran on a durable nonce. -/
theorem Guarded.block_copies {b : SlotBank} {tx : Txn} {blk : Block} {o : BlockOutcome}
    (h : Guarded b tx) (ho : Svm.executeBlock b blk = some o) (hv : o.valid = true)
    (i : Nat) (r : TxnOutcome) (hi : blk.txns[i]? = some tx) (hr : o.results[i]? = some r) :
    r.nonce.isSome = true := by
  unfold Svm.executeBlock at ho
  simp only [bind, Option.bind, pure] at ho
  split at ho
  · simp at ho
  · rename_i b1 h1
    dsimp only at ho
    split at ho
    · simp at ho
    · simp only [Option.some.injEq] at ho
      subst ho
      have hmem : r ∈ (Svm.executeBlockTxns b1 blk.txns).2 := List.mem_of_getElem? hr
      have hs : r.stage ≠ .rejected := by
        unfold BlockOutcome.valid at hv
        simp only [Bool.and_eq_true, List.all_eq_true] at hv
        simpa using hv.1 r hmem
      exact (h.of_same (prepare_same h1)).copies blk.txns b1 i r hi hr hs

/-- The bank a block leaves guards every transaction the block committed
without a durable nonce, if the block's hash is not the one the transaction
names.  `b` is the bank the transaction ran on, `later` the transactions
after it in the block. -/
theorem Guarded.of_block (b : SlotBank) (tx : Txn) (o : TxnOutcome) (later : List Txn)
    (blockhash hash : ByteArray) (b' : SlotBank)
    (hs : o.stage ≠ .rejected) (hn : o.nonce = none)
    (hcost : (b.commit tx o).costExceeded = false)
    (hne : blockhash ≠ tx.recentBlockhash)
    (hf : (Svm.executeBlockTxns (b.commit tx o) later).1.finalize blockhash = some (b', hash)) :
    Guarded b' tx :=
  ((Guarded.of_commit b tx o hs hn hcost).executeBlockTxns later _).finalize hne hf

end SlotBank

/-- **No transaction is executed twice.**  Over a chain of blocks, none of
whose hashes is the blockhash `tx` names: if the bank the chain starts from
guards `tx` (which committing `tx` establishes, `Guarded.of_commit`), then
the bank after every block of the chain still guards it.  A guarded
transaction is rejected unless it is admitted on a durable nonce
(`Guarded.rejects`, `Guarded.copies`). -/
theorem no_double_execution {tx : Txn} :
    ∀ (blocks : List (Nat × Block)) (b : SlotBank) (bankHash : ByteArray) (outs : List BlockOutcome),
      SlotBank.Guarded b tx → (∀ p ∈ blocks, p.2.blockhash ≠ tx.recentBlockhash) →
      executeBlocks b bankHash blocks = some outs → ∀ o ∈ outs, SlotBank.Guarded o.bank tx := by
  intro blocks
  induction blocks with
  | nil =>
    intro b bankHash outs _ _ h o ho
    unfold executeBlocks at h
    simp only [Option.some.injEq] at h
    subst h
    simp at ho
  | cons p rest ih =>
    intro b bankHash outs hg hne h o ho
    obtain ⟨slot, blk⟩ := p
    unfold executeBlocks at h
    simp only [bind, Option.bind, pure] at h
    have hc := hg.child bankHash slot
    split at h
    · -- A new epoch ends the chain; the bank is the child.
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at ho
      subst ho
      exact hc
    · split at h
      · simp at h
      · rename_i o1 ho1
        have hg1 : SlotBank.Guarded o1.bank tx :=
          hc.executeBlock (hne (slot, blk) (List.mem_cons_self ..)) ho1
        dsimp only at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp only [List.mem_singleton] at ho
          subst ho
          exact hg1
        · split at h
          · simp at h
          · rename_i os hos
            simp only [Option.some.injEq] at h
            subst h
            rcases List.mem_cons.mp ho with rfl | hmem
            · exact hg1
            · exact ih o1.bank o1.bankHash os hg1
                (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hos o hmem



/-- **No transaction is executed twice** (the statement about outcomes).
Over a chain of blocks none of whose hashes is the blockhash `tx` names,
starting from a bank that guards `tx`: in every valid block of the chain,
every copy of `tx` ran on a durable nonce.  So a transaction that was
committed without a durable nonce (`Guarded.of_block`) does not run again. -/
theorem no_double_execution_outcomes {tx : Txn} :
    ∀ (blocks : List (Nat × Block)) (b : SlotBank) (bankHash : ByteArray) (outs : List BlockOutcome),
      SlotBank.Guarded b tx → (∀ p ∈ blocks, p.2.blockhash ≠ tx.recentBlockhash) →
      executeBlocks b bankHash blocks = some outs →
      ∀ (j : Nat) (p : Nat × Block) (o : BlockOutcome), blocks[j]? = some p → outs[j]? = some o →
        o.valid = true →
        ∀ (i : Nat) (r : TxnOutcome), p.2.txns[i]? = some tx → o.results[i]? = some r →
          r.nonce.isSome = true := by
  intro blocks
  induction blocks with
  | nil => intro b bankHash outs _ _ _ j p o hj; simp at hj
  | cons q rest ih =>
    intro b bankHash outs hg hne h j p o hj ho hv i r hi hr
    obtain ⟨slot, blk⟩ := q
    unfold executeBlocks at h
    simp only [bind, Option.bind, pure] at h
    have hc := hg.child bankHash slot
    split at h
    · -- A new epoch ends the chain with an outcome without results.
      simp only [Option.some.injEq] at h
      subst h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
        subst ho
        simp at hr
      | succ j => simp at ho
    · split at h
      · simp at h
      · rename_i o1 ho1
        have hne1 := hne (slot, blk) (List.mem_cons_self ..)
        have hg1 : SlotBank.Guarded o1.bank tx := hc.executeBlock hne1 ho1
        have first : ∀ o, o = o1 → o.valid = true → ∀ p : Nat × Block, p = (slot, blk) →
            p.2.txns[i]? = some tx → o.results[i]? = some r → r.nonce.isSome = true := by
          intro o e hv p ep hi hr
          subst e ep
          exact hc.block_copies ho1 hv i r hi hr
        dsimp only at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ho
            exact first o ho.symm hv p hj.symm hi hr
          | succ j => simp at ho
        · split at h
          · simp at h
          · rename_i os hos
            simp only [Option.some.injEq] at h
            subst h
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ho
              exact first o ho.symm hv p hj.symm hi hr
            | succ j =>
              simp only [List.getElem?_cons_succ] at hj ho
              exact ih o1.bank o1.bankHash os hg1
                (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hos j p o hj ho hv i r hi hr

end Svm
