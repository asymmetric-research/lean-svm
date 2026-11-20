import Svm.Proof.Conservation
import Svm.Proof.SameCache
import Svm.Spec.Chain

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

namespace SlotBank

/-- Running more transactions keeps a recorded transaction recorded and the
blockhash queue as it is. -/
theorem executeBlockTxns_keeps (tx : Txn) :
    ∀ (txs : List Txn) (b : SlotBank) {last os}, b.isProcessed tx = true →
      executeBlockTxns b txs = .ok (last, os) →
      last.isProcessed tx = true ∧ last.blockhashQueue = b.blockhashQueue := by
  intro txs
  induction txs with
  | nil => intro b last os h run; cases run; exact ⟨h, rfl⟩
  | cons t rest ih =>
    intro b last os h run
    obtain ⟨next, tail, hc, hr, _⟩ := executeBlockTxns_cons_ok run
    obtain ⟨h1, h2⟩ := ih next (commit_isProcessed_of tx hc h) hr
    exact ⟨h1, h2.trans (commit_blockhashQueue hc)⟩

/-- **No replay within a block.**  Once a transaction without a durable
nonce has been committed, the same transaction is rejected wherever it
comes again in the block. -/
theorem no_replay_in_block (b : SlotBank) (tx : Txn) (o : TxnOutcome) (later : List Txn)
    {next last os} (ho : executeTxn b.toBank tx = o) (hn : o.nonce = none)
    (hc : b.commit tx o = .ok next) (run : executeBlockTxns next later = .ok (last, os)) :
    (executeTxn last.toBank tx).stage = .rejected := by
  -- The transaction was admitted on a recent blockhash.
  obtain ⟨a, inc⟩ := executeTxn_admitted ho (commit_ok_not_rejected hc)
  have hage := inc.facts.age
  rw [← inc.nonce, hn] at hage
  have hrecent : recentIn b.blockhashQueue tx = true := checkAge_none.mp hage
  -- It is recorded, and stays so.
  obtain ⟨hkept, hq⟩ := executeBlockTxns_keeps tx later next (commit_isProcessed hc hn) run
  rw [commit_blockhashQueue hc] at hq
  -- So it is rejected, since it cannot be admitted on a nonce.
  apply Classical.byContradiction
  intro hne
  obtain ⟨a', ha', hn'⟩ := replay_rejected _ tx hkept hne
  have hage' := (admitTxn_facts ha').age
  cases hnn : a'.nonce with
  | none => rw [hnn] at hn'; simp at hn'
  | some n' =>
    rw [hnn] at hage'
    have : checkAge last.toBank tx a'.keys a'.writable a'.before = .ok none :=
      checkAge_none.mpr (by change recentIn last.blockhashQueue tx = true; rwa [hq])
    rw [this] at hage'
    simp at hage'

/-! ## Across blocks -/

/-- The transaction cannot come again as an ordinary transaction: the bank
has it recorded, or the blockhash it names is no longer in the queue. -/
def Guarded (b : SlotBank) (tx : Txn) : Prop :=
  b.isProcessed tx = true ∨ b.blockhashQueue.any (·.1 = tx.recentBlockhash) = false

theorem Guarded.of_same {b b' : SlotBank} {tx : Txn} (h : Guarded b tx) (hs : SameCache b b') :
    Guarded b' tx := by
  unfold Guarded isProcessed at *
  rw [hs.1, hs.2]; exact h

/-- A footer keeps a guarded transaction guarded. -/
theorem Guarded.footer {b b' : SlotBank} {tx : Txn} {f : Footer}
    (h : Guarded b tx) (hf : Alpenglow.apply b f = .ok (some b')) : Guarded b' tx :=
  h.of_same (Alpenglow.apply_same hf)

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
  · obtain ⟨a, ⟨ha, _, _⟩⟩ := executeTxn_admitted rfl hs
    have hage := (admitTxn_facts ha).age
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
theorem Guarded.commit {b next : SlotBank} {tx t : Txn} {o : TxnOutcome} (h : Guarded b tx)
    (hc : b.commit t o = .ok next) : Guarded next tx := by
  rcases h with h | h
  · exact Or.inl (commit_isProcessed_of tx hc h)
  · exact Or.inr (by rw [commit_blockhashQueue hc]; exact h)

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
    ∀ (txs : List Txn) {b last os}, Guarded b tx → executeBlockTxns b txs = .ok (last, os) → Guarded last tx := by
  intro txs
  induction txs with
  | nil => intro b last os h run; cases run; exact h
  | cons t rest ih =>
    intro b last os h run
    obtain ⟨_, _, hc, hr, _⟩ := executeBlockTxns_cons_ok run
    exact ih (h.commit hc) hr

theorem Guarded.child {b : SlotBank} {tx : Txn} (h : Guarded b tx) (bankHash : ByteArray) (slot : Nat) :
    Guarded (b.child bankHash slot) tx :=
  h.of_same ⟨rfl, rfl⟩

theorem Guarded.applyFooter {b b' : SlotBank} {tx : Txn} {f : Option Footer} (h : Guarded b tx)
    (hf : b.applyFooter f = .ok (some b')) : Guarded b' tx := by
  cases f with
  | none =>
    simp only [SlotBank.applyFooter, Except.ok.injEq, Option.some.injEq] at hf
    exact hf ▸ h
  | some f => exact h.footer hf

/-- A block that `executeBlock` processed: its bank was prepared, its
transactions ran, and then either its footer applied and the slot ended,
or the footer is a modelling gap and the bank is as the transactions left
it. -/
theorem _root_.Svm.executeBlock_ok {b : SlotBank} {blk : Block} {o : BlockOutcome}
    (ho : Svm.executeBlock b blk = .ok o) :
    ∃ b1 last, b.prepare = some b1 ∧ Svm.executeBlockTxns b1 blk.txns = .ok (last, o.results) ∧
      ((∃ gap, last.applyFooter blk.footer = .error gap ∧ o.bank = last) ∨
       ∃ b3, last.applyFooter blk.footer = .ok (some b3) ∧
          b3.finalize blk.blockhash = some (o.bank, o.bankHash)) := by
  unfold Svm.executeBlock at ho
  cases hp : b.prepare with
  | none => simp [hp, throw] at ho
  | some b1 =>
    cases hr : Svm.executeBlockTxns b1 blk.txns with
    | error e => simp [hp, hr, bind, Except.bind] at ho
    | ok p =>
      obtain ⟨last, os⟩ := p
      simp only [hp, hr, bind, Except.bind] at ho
      cases hf : last.applyFooter blk.footer with
      | error gap =>
        simp [hf, pure, Except.pure] at ho
        subst o
        exact ⟨b1, last, rfl, hr, Or.inl ⟨gap, hf, rfl⟩⟩
      | ok opt =>
        cases opt with
        | none => simp [hf, throw] at ho
        | some b3 =>
          cases hfin : b3.finalize blk.blockhash with
          | none => simp [hf, hfin, throw] at ho
          | some p =>
            obtain ⟨bank, hash⟩ := p
            simp [hf, hfin, pure, Except.pure] at ho
            subst o
            exact ⟨b1, last, rfl, hr, Or.inr ⟨b3, hf, hfin⟩⟩

/-- A block whose hash is not the one the transaction names keeps the
transaction guarded. -/
theorem Guarded.executeBlock {b : SlotBank} {tx : Txn} {blk : Block} {o : BlockOutcome}
    (h : Guarded b tx) (hne : blk.blockhash ≠ tx.recentBlockhash) (ho : executeBlock b blk = .ok o) :
    Guarded o.bank tx := by
  obtain ⟨b1, last, h1, run, hrest⟩ := executeBlock_ok ho
  have hg := (h.of_same (prepare_same h1)).executeBlockTxns blk.txns run
  rcases hrest with ⟨_, -, hb⟩ | ⟨b3, hf, hfin⟩
  · exact hb ▸ hg
  · exact (hg.applyFooter hf).finalize hne hfin

/-- Committing a transaction without a durable nonce guards it. -/
theorem Guarded.of_commit {b next : SlotBank} {tx : Txn} {o : TxnOutcome}
    (hc : b.commit tx o = .ok next) (hn : o.nonce = none) : Guarded next tx :=
  Or.inl (commit_isProcessed hc hn)

/-- A guarded transaction that is not rejected ran on a durable nonce. -/
theorem Guarded.nonce {b : SlotBank} {tx : Txn} (h : Guarded b tx)
    (hs : (executeTxn b.toBank tx).stage ≠ .rejected) :
    (executeTxn b.toBank tx).nonce.isSome = true := by
  obtain ⟨a, n, ha, hn⟩ := h.rejects hs
  rw [(executeTxn_included ha rfl hs).nonce, hn]; rfl

/-- On a bank that guards `tx`, every copy of `tx` among the transactions
run is rejected or runs on a durable nonce. -/
theorem Guarded.copies {tx : Txn} :
    ∀ (txs : List Txn) {b last os}, Guarded b tx → Svm.executeBlockTxns b txs = .ok (last, os) →
      ∀ (i : Nat) (o : TxnOutcome), txs[i]? = some tx → os[i]? = some o → o.nonce.isSome = true := by
  intro txs
  induction txs with
  | nil => intro b last os _ _ i o hi; simp at hi
  | cons t rest ih =>
    intro b last os h run i o hi ho
    obtain ⟨_, _, hc, hr, rfl⟩ := executeBlockTxns_cons_ok run
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ho
      subst hi ho
      exact h.nonce (commit_ok_not_rejected hc)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi ho
      exact ih (h.commit hc) hr j o hi ho

/-- There is one outcome per transaction. -/
theorem executeBlockTxns_length :
    ∀ (txs : List Txn) {b last os}, Svm.executeBlockTxns b txs = .ok (last, os) → os.length = txs.length := by
  intro txs
  induction txs with
  | nil => intro b last os h; cases h; rfl
  | cons t rest ih =>
    intro b last os h
    obtain ⟨_, _, _, hr, rfl⟩ := executeBlockTxns_cons_ok h
    simp only [List.length_cons, ih hr]

/-- In a valid block built on a bank that guards `tx`, every copy of `tx`
ran on a durable nonce. -/
theorem Guarded.block_copies {b : SlotBank} {tx : Txn} {blk : Block} {o : BlockOutcome}
    (h : Guarded b tx) (ho : Svm.executeBlock b blk = .ok o)
    (i : Nat) (r : TxnOutcome) (hi : blk.txns[i]? = some tx) (hr : o.results[i]? = some r) :
    r.nonce.isSome = true := by
  obtain ⟨_, _, h1, run, -⟩ := executeBlock_ok ho
  exact (h.of_same (prepare_same h1)).copies blk.txns run i r hi hr

/-- The bank a block leaves guards every transaction the block committed
without a durable nonce, if the block's hash is not the one the transaction
names.  `b` is the bank the transaction ran on, `later` the transactions
after it in the block. -/
theorem Guarded.of_block (b : SlotBank) (tx : Txn) (o : TxnOutcome) (later : List Txn)
    (blockhash hash : ByteArray) (b' : SlotBank)
    {next last os} (hn : o.nonce = none)
    (hc : b.commit tx o = .ok next) (run : Svm.executeBlockTxns next later = .ok (last, os))
    (hne : blockhash ≠ tx.recentBlockhash)
    (hf : last.finalize blockhash = some (b', hash)) :
    Guarded b' tx :=
  ((Guarded.of_commit hc hn).executeBlockTxns later run).finalize hne hf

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
      executeBlocks b bankHash blocks = .ok outs → ∀ o ∈ outs, SlotBank.Guarded o.bank tx := by
  intro blocks
  induction blocks with
  | nil =>
    intro b bankHash outs _ _ h o ho
    unfold executeBlocks at h
    simp only [Except.ok.injEq] at h
    subst h
    simp at ho
  | cons p rest ih =>
    intro b bankHash outs hg hne h o ho
    obtain ⟨slot, blk⟩ := p
    unfold executeBlocks at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    have hc := hg.child bankHash slot
    split at h
    · -- A new epoch ends the chain; the bank is the child.
      simp only [Except.ok.injEq] at h
      subst h
      simp only [List.mem_singleton] at ho
      subst ho
      exact hc
    · split at h
      · simp at h
      · rename_i o1 ho1
        have hg1 : SlotBank.Guarded o1.bank tx :=
          hc.executeBlock (hne (slot, blk) (List.mem_cons_self ..)) ho1
        split at h
        · simp only [Except.ok.injEq] at h
          subst h
          simp only [List.mem_singleton] at ho
          subst ho
          exact hg1
        · split at h
          · simp at h
          · rename_i os hos
            simp only [Except.ok.injEq] at h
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
      executeBlocks b bankHash blocks = .ok outs →
      ∀ (j : Nat) (p : Nat × Block) (o : BlockOutcome), blocks[j]? = some p → outs[j]? = some o →
        ∀ (i : Nat) (r : TxnOutcome), p.2.txns[i]? = some tx → o.results[i]? = some r →
          r.nonce.isSome = true := by
  intro blocks
  induction blocks with
  | nil => intro b bankHash outs _ _ _ j p o hj; simp at hj
  | cons q rest ih =>
    intro b bankHash outs hg hne h j p o hj ho i r hi hr
    obtain ⟨slot, blk⟩ := q
    unfold executeBlocks at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    have hc := hg.child bankHash slot
    split at h
    · -- A new epoch ends the chain with an outcome without results.
      simp only [Except.ok.injEq] at h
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
        have first : ∀ o, o = o1 → ∀ p : Nat × Block, p = (slot, blk) →
            p.2.txns[i]? = some tx → o.results[i]? = some r → r.nonce.isSome = true := by
          intro o e p ep hi hr
          subst e ep
          exact hc.block_copies ho1 i r hi hr
        split at h
        · simp only [Except.ok.injEq] at h
          subst h
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ho
            exact first o ho.symm p hj.symm hi hr
          | succ j => simp at ho
        · split at h
          · simp at h
          · rename_i os hos
            simp only [Except.ok.injEq] at h
            subst h
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ho
              exact first o ho.symm p hj.symm hi hr
            | succ j =>
              simp only [List.getElem?_cons_succ] at hj ho
              exact ih o1.bank o1.bankHash os hg1
                (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hos j p o hj ho i r hi hr

end Svm
