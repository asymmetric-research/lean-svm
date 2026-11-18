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

end SlotBank

end Svm
