import Svm.Spec.Alpenglow
import Svm.Proof.Lib.Post

/-!
# Steps that leave the status cache and the blockhash queue alone

`SameCache b b'`: the two banks have the same status cache and blockhash
queue, which is all the replay guard (`SlotBank.Guarded`,
`Svm/Proof/Replay.lean`) depends on.  The steps of a slot other than
committing transactions and registering the blockhash keep both: preparing
the bank, the slot history, settling fees, burning the incinerator, and the
block footer (`Alpenglow.apply_same`), which only stores the clock and vote
accounts.
-/

namespace Svm

namespace SlotBank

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

theorem prepareBlock_same {b b' : SlotBank} (h : b.prepareBlock = .ok b') : SameCache b b' := by
  unfold prepareBlock at h
  cases he : Epoch.prepare b with
  | error e => simp [he, Except.mapError, bind, Except.bind] at h
  | ok epoch =>
    cases hp : (b.takeEpoch epoch).prepare with
    | none => simp [he, hp, Except.mapError, bind, Except.bind, throw] at h
    | some p =>
      simp [he, hp, Except.mapError, bind, Except.bind, pure, Except.pure] at h
      subst b'
      exact (show SameCache b (b.takeEpoch epoch) from ⟨rfl,rfl⟩).trans (prepare_same hp)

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

end SlotBank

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

end Svm
