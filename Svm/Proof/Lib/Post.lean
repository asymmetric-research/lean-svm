import Svm.Spec.Basic

/-!
# What a computation in `Except` returns

`Post Q m`: every value `m` can return satisfies `Q`.  With rules for
`pure`, `throw`, bind and `for` loops (an invariant of the loop's
accumulator), this is enough to follow a `do` block in `Except` that
threads a state through loops, such as the serializer or the reward loop
of the block footer.
-/

namespace Svm

/-- Every value `m` can return has the property `Q`. -/
structure Post {ε α : Type} (Q : α → Prop) (m : Except ε α) : Prop where
  out : ∀ a, m = .ok a → Q a

namespace Post
variable {ε α β : Type}

theorem pure {Q : α → Prop} {a : α} (h : Q a) : Post Q (Pure.pure a : Except ε α) :=
  ⟨by intro b hb; cases hb; exact h⟩

theorem throw {Q : α → Prop} (e : ε) : Post Q (throw e : Except ε α) :=
  ⟨by intro b hb; cases hb⟩

theorem throw_bind {Q : β → Prop} (e : ε) (f : α → Except ε β) :
    Post Q ((MonadExcept.throw e : Except ε α) >>= f) :=
  ⟨by intro b hb; cases hb⟩

theorem bind {Q : β → Prop} (R : α → Prop) {m : Except ε α} {f : α → Except ε β}
    (hm : Post R m) (hf : ∀ a, R a → Post Q (f a)) : Post Q (m >>= f) := by
  refine ⟨fun b hb => ?_⟩
  cases m with
  | error e => cases hb
  | ok a => exact (hf a (hm.out a rfl)).out b hb

/-- The accumulator a loop step hands on. -/
def stepVal {β : Type} : ForInStep β → β
  | .done b => b
  | .yield b => b

theorem forIn_list {γ : Type} {I : β → Prop} (xs : List γ) (init : β)
    (f : γ → β → Except ε (ForInStep β))
    (hf : ∀ x b, I b → Post (fun r => I (stepVal r)) (f x b))
    (h0 : I init) : Post I (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact Post.pure h0
  | cons x rest ih =>
    rw [List.forIn_cons]
    refine bind _ (hf x init h0) ?_
    intro r hr
    cases r with
    | done b => exact Post.pure hr
    | yield b => exact ih b hr

theorem forIn_range {I : β → Prop} (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → Except ε (ForInStep β))
    (hf : ∀ x b, I b → Post (fun r => I (stepVal r)) (f x b))
    (h0 : I init) : Post I (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list _ _ _ hf h0

end Post

end Svm
