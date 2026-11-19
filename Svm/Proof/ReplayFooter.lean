import Svm.Proof.Replay
import Svm.Proof.Keeps.Serialize
import Svm.Spec.Alpenglow

/-!
# The block footer keeps the replay guard

`executeBlocks` runs blocks without their footers; a real block applies
one after its transactions.  Applying a footer stores accounts only (the
clock and vote accounts), so it changes neither the status cache nor the
blockhash queue, and a transaction that is guarded stays guarded
(`Guarded.footer`).
-/

namespace Svm
open SlotBank

namespace Alpenglow

theorem storeVote_same (b : SlotBank) (key : Pubkey) (a : Account) (s : Vote.VoteState) :
    SameCache b (storeVote b key a s) := by
  unfold storeVote
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem applyClock_same {b b' : SlotBank} {f : Footer} (h : applyClock b f = some b') :
    SameCache b b' := by
  unfold applyClock at h
  same_cache h

theorem applyRewards_same (b : SlotBank) (p : FooterPlan) :
    Post (fun b' => SameCache b b') (applyRewards b p) := by
  unfold applyRewards
  dsimp only
  refine Post.bind (fun acc => SameCache b acc.1) ?_ ?_
  · apply Post.forIn_list
    · intro key acc hacc
      repeat' split
      all_goals first
        | exact Post.pure hacc
        | exact Post.pure (hacc.trans (storeVote_same ..))
        | exact Post.throw_bind _ _
    · exact SameCache.refl b
  · intro acc hacc
    repeat' split
    all_goals first
      | exact Post.pure hacc
      | exact Post.pure (hacc.trans (storeVote_same ..))
      | exact Post.throw _

/-- Applying a footer changes neither the status cache nor the blockhash
queue. -/
theorem apply_same {b b' : SlotBank} {f : Footer} (h : apply b f = .ok (some b')) :
    SameCache b b' := by
  unfold apply at h
  cases hc : applyClock b f with
  | none => simp [hc, pure, Except.pure] at h
  | some b1 =>
    simp only [hc, bind, Except.bind] at h
    cases hp : plan b1 f with
    | error e => simp [hp] at h
    | ok p? =>
      simp only [hp] at h
      cases p? with
      | none => simp [pure, Except.pure] at h
      | some p =>
        simp only at h
        cases hr : applyRewards b1 p with
        | error e => simp [hr] at h
        | ok b2 =>
          simp only [hr, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
          subst h
          exact (applyClock_same hc).trans ((applyRewards_same b1 p).out b2 hr)

end Alpenglow

/-- A footer keeps a guarded transaction guarded. -/
theorem SlotBank.Guarded.footer {b b' : SlotBank} {tx : Txn} {f : Footer}
    (h : Guarded b tx) (hf : Alpenglow.apply b f = .ok (some b')) : Guarded b' tx :=
  h.of_same (Alpenglow.apply_same hf)

end Svm
