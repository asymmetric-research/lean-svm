import Svm.Proof.ProgramAccounts

/-! Compose program invariants using the bank and outcome at each step of
the runtime's actual transaction loop. -/
namespace Svm
namespace SlotBank

/-- Positivity is intrinsic to every finite bank, including commit results. -/
theorem Live.commit {b next : SlotBank} (_live : b.Live) {tx : Txn} {o : TxnOutcome}
    (_hc : b.commit tx o = .ok next) : next.Live := next.live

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
