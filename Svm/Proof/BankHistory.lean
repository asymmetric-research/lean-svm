import Svm.Proof.ProgramAccounts

/-! Compose program invariants using the bank and outcome at each step of
the runtime's actual transaction loop. -/
namespace Svm
namespace SlotBank

private theorem Live.commitSteps {b : SlotBank} (live : b.Live) (o : TxnOutcome) (slots : List Nat) :
    (slots.foldl (commitStep o) b).Live := by
  induction slots generalizing b with
  | nil => exact live
  | cons i rest ih =>
    apply ih
    unfold commitStep
    split
    · exact Live.put live _ _
    · exact live

private theorem Live.rollback {b : SlotBank} (live : b.Live) (o : TxnOutcome) : (b.rollback o).Live := by
  unfold SlotBank.rollback
  repeat' first | exact live | apply Live.put | split

/-- Every commit preserves the bank convention that stored accounts have
positive lamports, including nonce and fee writes on rollback. -/
theorem Live.commit {b next : SlotBank} (live : b.Live) {tx : Txn} {o : TxnOutcome}
    (hc : b.commit tx o = .ok next) : next.Live := by
  intro k a found
  rw [commit_ok_accounts hc, commitAccounts_account_cases] at found
  split at found
  · exact live k a found
  · split at found
    · exact live.commitSteps o _ k a found
    · exact live.rollback o k a found

end SlotBank

/-- Each listed transaction meets a condition in the bank produced by the
preceding commits. Conditions may inspect the real outcome of the transaction. -/
def EveryTxn (condition : SlotBank → Txn → TxnOutcome → Prop) (b : SlotBank) : List Txn → Prop
  | [] => True
  | tx :: rest => ∀ o, executeTxn b.toBank tx = .ok o → condition b tx o ∧ ∀ next, b.commit tx o = .ok next →
      EveryTxn condition next rest

/-- One inductive invariant can be carried through a whole transaction list. -/
theorem EveryTxn.preserves {condition : SlotBank → Txn → TxnOutcome → Prop} {P : SlotBank → Prop} {b : SlotBank}
    {txs : List Txn} (covered : EveryTxn condition b txs) (initial : P b)
    (step : ∀ bank tx o next, executeTxn bank.toBank tx = .ok o → condition bank tx o → P bank → bank.commit tx o = .ok next → P next)
    {last os} (run : executeBlockTxns b txs = .ok (last, os)) : P last := by
  induction txs generalizing b os with
  | nil => cases run; exact initial
  | cons tx rest ih =>
    obtain ⟨o, next, tail, he, hc, hr, rfl⟩ := executeBlockTxns_cons_ok run
    have current := covered o he
    exact ih (current.2 next hc) (step b tx o next he current.1 initial hc) hr

end Svm
