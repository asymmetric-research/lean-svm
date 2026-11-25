/-!
# A program logic for `ExceptT ε (StateM σ)`

The runtime's programs (builtins, syscalls, deserialization) are written in
`ExceptT ε (StateM σ)`.  Everything here is about such programs and knows
nothing about Solana.

* `Wp m s Φ`: the result and the final state of running `m` from `s`
  satisfy `Φ`.  The other notions are instances of it, and their rules are
  proved from the rules of `Wp`.
* `Inv P m`: every run keeps the property `P` of the state, whether it
  succeeds or fails.  What most proofs about programs state.
* `InvAt P s m`: the same, from the one state `s`.  For a write that is
  justified by a check made earlier on the same state.
* `OkAt Q s m`: if the run from `s` succeeds, its final state satisfies `Q`.
  For what a successful run establishes.
* `Reads m g`: `m` returns `g s` and leaves the state alone; `ReadOnly m`:
  it leaves the state alone, whatever it returns.  A step known by `Reads`
  is handled by `bind_value` (it always returns a value), `bind_reads` (it
  may fail) or `bind_fails` (it always fails).

The rules follow the shape of `do` blocks (bind, `if`, `match`, loops,
`try`/`catch`); `Svm/Proof/Lib/StateTactic.lean` applies them.
-/

namespace Svm

/-- The result and the final state of running `m` from `s` satisfy `Φ`. -/
def Wp {σ ε α : Type} (m : ExceptT ε (StateM σ) α) (s : σ) (Φ : Except ε α → σ → Prop) : Prop :=
  Φ (m.run.run s).1 (m.run.run s).2

/-- `m` returns `g s` and leaves the state alone. -/
def Reads {σ ε α : Type} (m : ExceptT ε (StateM σ) α) (g : σ → Except ε α) : Prop :=
  ∀ s, m.run.run s = (g s, s)

namespace Wp
variable {σ ε α β : Type} {m : ExceptT ε (StateM σ) α} {s : σ} {Φ Ψ : Except ε α → σ → Prop}

theorem mono (h : Wp m s Φ) (hΦ : ∀ r s', Φ r s' → Ψ r s') : Wp m s Ψ := hΦ _ _ h

/-- Running a bind: the first step, then the second from where it ended. -/
theorem run_bind (m : ExceptT ε (StateM σ) α) (f : α → ExceptT ε (StateM σ) β) (s : σ) :
    (m >>= f).run.run s = match m.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases m.run.run s with ⟨r, s'⟩
  cases r <;> rfl

/-- Recover the intermediate value and state of a successful computation. -/
theorem bind_eq_ok {f : α → ExceptT ε (StateM σ) β} {b : β} {last : σ}
    (h : (m >>= f).run.run s = (.ok b, last)) :
    ∃ a mid, m.run.run s = (.ok a, mid) ∧ (f a).run.run mid = (.ok b, last) := by
  rw [run_bind] at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h

theorem bind {f : α → ExceptT ε (StateM σ) β} {Φ : Except ε β → σ → Prop} :
    Wp (m >>= f) s Φ ↔ Wp m s (fun r s' => match r with
      | .ok a => Wp (f a) s' Φ
      | .error e => Φ (.error e) s') := by
  unfold Wp
  rw [run_bind]
  rcases m.run.run s with ⟨r, s'⟩
  cases r <;> exact Iff.rfl

theorem tryCatch {h : ε → ExceptT ε (StateM σ) α} :
    Wp (MonadExcept.tryCatch m h) s Φ ↔ Wp m s (fun r s' => match r with
      | .ok a => Φ (.ok a) s'
      | .error e => Wp (h e) s' Φ) := by
  unfold Wp
  have e : (MonadExcept.tryCatch m h : ExceptT ε (StateM σ) α).run.run s =
      match m.run.run s with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => (h e).run.run s' := by
    simp only [MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.run,
      ExceptT.mk, StateT.run]
    have hb : ∀ (x : StateM σ (Except ε α)) (k : Except ε α → StateM σ (Except ε α)) (s : σ),
        (x >>= k) s = k (x s).1 (x s).2 := fun _ _ _ => rfl
    rw [hb]
    rcases m s with ⟨r, s'⟩
    cases r <;> rfl
  rw [e]
  rcases m.run.run s with ⟨r, s'⟩
  cases r <;> exact Iff.rfl

theorem reads {g : σ → Except ε α} (hr : Reads m g) : Wp m s Φ ↔ Φ (g s) s := by
  unfold Wp; rw [hr s]

end Wp

/-- `m` keeps the property `P` of the state, whether it succeeds or fails. -/
structure Inv {σ ε α : Type} (P : σ → Prop) (m : ExceptT ε (StateM σ) α) : Prop where
  keep : ∀ s, P s → P (m.run.run s).2

/-- `m` keeps `P` when started in the state `s`. -/
structure InvAt {σ ε α : Type} (P : σ → Prop) (s : σ) (m : ExceptT ε (StateM σ) α) : Prop where
  keep : P s → P (m.run.run s).2

/-- If `m`, started in the state `s`, succeeds, the state it ends in
satisfies `Q`. -/
structure OkAt {σ ε α : Type} (Q : σ → Prop) (s : σ) (m : ExceptT ε (StateM σ) α) : Prop where
  ok : ∀ a s', m.run.run s = (.ok a, s') → Q s'

/-- `m` leaves the state alone, whatever it returns. -/
abbrev ReadOnly {σ ε α : Type} (m : ExceptT ε (StateM σ) α) : Prop :=
  ∀ s0, Inv (fun s => s = s0) m

/-! ## Between the notions and `Wp` -/

section
variable {σ ε α : Type} {m : ExceptT ε (StateM σ) α} {s : σ} {P : σ → Prop}

theorem Inv.wp (h : Inv P m) (s : σ) (hs : P s) : Wp m s (fun _ s' => P s') := h.keep s hs

theorem Inv.of_wp (h : ∀ s, P s → Wp m s (fun _ s' => P s')) : Inv P m := ⟨h⟩

theorem InvAt.wp (h : InvAt P s m) (hs : P s) : Wp m s (fun _ s' => P s') := h.keep hs

theorem InvAt.of_wp (h : P s → Wp m s (fun _ s' => P s')) : InvAt P s m := ⟨h⟩

theorem OkAt.wp {Q : σ → Prop} (h : OkAt Q s m) : Wp m s (fun r s' => ∀ a, r = .ok a → Q s') := by
  intro a ha
  exact h.ok a _ (Prod.ext ha rfl)

theorem OkAt.of_wp {Q : σ → Prop} (h : Wp m s (fun r s' => ∀ a, r = .ok a → Q s')) : OkAt Q s m :=
  ⟨fun a s' e => by unfold Wp at h; rw [e] at h; exact h a rfl⟩

theorem Inv.of_at (h : ∀ s, InvAt P s m) : Inv P m := ⟨fun s => (h s).keep⟩

theorem Reads.readOnly {g : σ → Except ε α} (hr : Reads m g) : ReadOnly m :=
  fun _ => ⟨fun s hs => by rw [hr s]; exact hs⟩

/-- The final state of a read-only program is the initial one. -/
theorem ReadOnly.run (h : ReadOnly m) (s : σ) : (m.run.run s).2 = s := (h s).keep s rfl

end

/-! ## `Inv` -/

namespace Inv
variable {σ ε α β : Type} {P : σ → Prop}

/-- A step that does not change the state. -/
theorem same {m : ExceptT ε (StateM σ) α} (h : ∀ s, (m.run.run s).2 = s) : Inv P m :=
  ⟨fun s hs => by rw [h s]; exact hs⟩

/-- The state a run of `m` ended in has the property. -/
theorem keep_of_eq {m : ExceptT ε (StateM σ) α} (hm : Inv P m) {s s' : σ} {r : Except ε α}
    (he : m.run.run s = (r, s')) (h : P s) : P s' := by
  have := hm.keep s h
  rw [he] at this; exact this

theorem pure (a : α) : Inv P (Pure.pure a : ExceptT ε (StateM σ) α) := ⟨fun _ h => h⟩

theorem throw (e : ε) : Inv P (throw e : ExceptT ε (StateM σ) α) := ⟨fun _ h => h⟩

theorem get : Inv P (get : ExceptT ε (StateM σ) σ) := ⟨fun _ h => h⟩

theorem set {s : σ} (h : P s) : Inv P (MonadStateOf.set s : ExceptT ε (StateM σ) PUnit) :=
  ⟨fun _ _ => h⟩

theorem modify {f : σ → σ} (h : ∀ s, P s → P (f s)) :
    Inv P (_root_.modify f : ExceptT ε (StateM σ) PUnit) := ⟨fun s hs => h s hs⟩

theorem bind {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    (hm : Inv P m) (hf : ∀ a, Inv P (f a)) : Inv P (m >>= f) :=
  of_wp fun s hs => Wp.bind.mpr <| Wp.mono (hm.wp s hs) fun r s' h => by
    cases r with
    | ok a => exact (hf a).wp s' h
    | error e => exact h

theorem map {m : ExceptT ε (StateM σ) α} (f : α → β) (hm : Inv P m) : Inv P (f <$> m) := by
  rw [map_eq_pure_bind]
  exact bind hm fun a => Inv.pure (f a)

theorem tryCatch {m : ExceptT ε (StateM σ) α} {h : ε → ExceptT ε (StateM σ) α}
    (hm : Inv P m) (hh : ∀ e, Inv P (h e)) : Inv P (MonadExcept.tryCatch m h) :=
  of_wp fun s hs => Wp.tryCatch.mpr <| Wp.mono (hm.wp s hs) fun r s' h' => by
    cases r with
    | ok a => exact h'
    | error e => exact (hh e).wp s' h'

theorem and {Q : σ → Prop} {m : ExceptT ε (StateM σ) α} (hp : Inv P m) (hq : Inv Q m) :
    Inv (fun s => P s ∧ Q s) m :=
  ⟨fun s h => ⟨hp.keep s h.1, hq.keep s h.2⟩⟩

theorem ite {c : Prop} [Decidable c] {a b : ExceptT ε (StateM σ) α}
    (ha : c → Inv P a) (hb : ¬c → Inv P b) : Inv P (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

/-- After reading the state, the rest may use that the property holds of
what was read. -/
theorem bind_get {f : σ → ExceptT ε (StateM σ) β} (hf : ∀ s, P s → Inv P (f s)) :
    Inv P ((MonadState.get : ExceptT ε (StateM σ) σ) >>= f) :=
  ⟨fun s hs => (hf s hs).keep s hs⟩

/-- Reading the state under a conjunction: both parts are known of what
was read. -/
theorem bind_get_and {A B : σ → Prop} {f : σ → ExceptT ε (StateM σ) β}
    (hf : ∀ s, A s → B s → Inv (fun s => A s ∧ B s) (f s)) :
    Inv (fun s => A s ∧ B s) ((MonadState.get : ExceptT ε (StateM σ) σ) >>= f) :=
  ⟨fun s hs => (hf s hs.1 hs.2).keep s hs⟩

theorem forIn_list {γ : Type} (xs : List γ) (init : β)
    (f : γ → β → ExceptT ε (StateM σ) (ForInStep β))
    (hf : ∀ x b, Inv P (f x b)) : Inv P (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact Inv.pure init
  | cons x rest ih =>
    rw [List.forIn_cons]
    apply bind (hf x init)
    intro r
    cases r with
    | done b => exact Inv.pure b
    | yield b => exact ih b

theorem forIn_range (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → ExceptT ε (StateM σ) (ForInStep β))
    (hf : ∀ x b, Inv P (f x b)) : Inv P (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list _ _ _ hf

theorem forIn_array {γ : Type} (xs : Array γ) (init : β)
    (f : γ → β → ExceptT ε (StateM σ) (ForInStep β))
    (hf : ∀ x b, Inv P (f x b)) : Inv P (forIn xs init f) := by
  rw [← Array.forIn_toList]
  exact forIn_list _ _ _ hf

/-- A loop whose body may use that the element is in the list. -/
theorem forIn'_list {γ : Type} (xs : List γ) (init : β)
    (f : (x : γ) → x ∈ xs → β → ExceptT ε (StateM σ) (ForInStep β))
    (hf : ∀ x h b, Inv P (f x h b)) : Inv P (forIn' xs init f) := by
  induction xs generalizing init with
  | nil => exact Inv.pure init
  | cons x rest ih =>
    rw [List.forIn'_cons]
    apply bind (hf x _ init)
    intro r
    cases r with
    | done b => exact Inv.pure b
    | yield b => exact ih b _ (fun _ _ _ => hf _ _ _)

/-- A loop over a range whose body uses the index's bound. -/
theorem forIn'_range (r : Std.Legacy.Range) (init : β)
    (f : (x : Nat) → x ∈ r → β → ExceptT ε (StateM σ) (ForInStep β))
    (hf : ∀ x h b, Inv P (f x h b)) : Inv P (forIn' r init f) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact forIn'_list _ _ _ fun _ _ _ => hf _ _ _

end Inv

/-! ## `InvAt` -/

namespace InvAt
variable {σ ε α β : Type} {P : σ → Prop} {s : σ}

theorem of_inv {m : ExceptT ε (StateM σ) α} (h : Inv P m) : InvAt P s m := ⟨h.keep s⟩

theorem pure (a : α) : InvAt P s (Pure.pure a : ExceptT ε (StateM σ) α) := ⟨fun h => h⟩

theorem throw (e : ε) : InvAt P s (throw e : ExceptT ε (StateM σ) α) := ⟨fun h => h⟩

theorem modify {f : σ → σ} (h : P s → P (f s)) :
    InvAt P s (_root_.modify f : ExceptT ε (StateM σ) PUnit) := ⟨h⟩

/-- Use that `P` holds of the state. -/
theorem assume {m : ExceptT ε (StateM σ) α} (h : P s → InvAt P s m) : InvAt P s m :=
  ⟨fun hs => (h hs).keep hs⟩

/-- A step that keeps `P` from this state, followed by one that does from
every state. -/
theorem bind {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    (hm : InvAt P s m) (hf : ∀ a s', InvAt P s' (f a)) : InvAt P s (m >>= f) :=
  of_wp fun hs => Wp.bind.mpr <| Wp.mono (hm.wp hs) fun r s' h => by
    cases r with
    | ok a => exact (hf a s').wp h
    | error e => exact h

/-- A step that reads `g s`, followed by one that keeps `P` from this state
for what was read. -/
theorem bind_reads {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    {g : σ → Except ε α} (hr : Reads m g) (h : ∀ a, g s = .ok a → InvAt P s (f a)) :
    InvAt P s (m >>= f) :=
  of_wp fun hs => Wp.bind.mpr <| (Wp.reads hr).mpr <| by
    cases hg : g s with
    | ok a => exact (h a hg).wp hs
    | error e => exact hs

/-- A step that reads a value, always. -/
theorem bind_value {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β} {g : σ → α}
    (hr : Reads m (fun s => .ok (g s))) (h : InvAt P s (f (g s))) : InvAt P s (m >>= f) :=
  bind_reads hr fun _ e => by cases e; exact h

/-- A step that always fails, without changing the state. -/
theorem fails {m : ExceptT ε (StateM σ) α} {e : ε} (hr : Reads m (fun _ => .error e)) :
    InvAt P s m :=
  of_wp fun hs => (Wp.reads hr).mpr hs

theorem bind_fails {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β} {e : ε}
    (hr : Reads m (fun _ => .error e)) : InvAt P s (m >>= f) :=
  bind_reads hr fun _ h => by cases h

/-- A step that leaves the state alone, whatever it returns. -/
theorem bind_ro {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    (hro : ReadOnly m) (h : ∀ a, InvAt P s (f a)) : InvAt P s (m >>= f) :=
  bind_reads (g := fun s => (m.run.run s).1) (fun s => Prod.ext rfl (hro.run s)) fun a _ => h a

theorem bind_get {f : σ → ExceptT ε (StateM σ) β} (h : InvAt P s (f s)) :
    InvAt P s (get >>= f) := ⟨h.keep⟩

theorem pure_bind {a : α} {f : α → ExceptT ε (StateM σ) β} (h : InvAt P s (f a)) :
    InvAt P s (Pure.pure a >>= f) := by
  rw [LawfulMonad.pure_bind]; exact h

theorem throw_bind {e : ε} {f : α → ExceptT ε (StateM σ) β} :
    InvAt P s ((MonadExcept.throw e : ExceptT ε (StateM σ) α) >>= f) := ⟨fun h => h⟩

end InvAt

/-! ## `OkAt` -/

namespace OkAt
variable {σ ε α β : Type} {Q : σ → Prop} {s : σ}

theorem pure {a : α} (h : Q s) : OkAt Q s (Pure.pure a : ExceptT ε (StateM σ) α) :=
  ⟨fun _ _ e => by cases e; exact h⟩

theorem throw (e : ε) : OkAt Q s (throw e : ExceptT ε (StateM σ) α) :=
  ⟨fun _ _ h => by cases h⟩

theorem modify {f : σ → σ} (h : Q (f s)) :
    OkAt Q s (_root_.modify f : ExceptT ε (StateM σ) PUnit) :=
  ⟨fun _ _ e => by cases e; exact h⟩

theorem mono {Q' : σ → Prop} {m : ExceptT ε (StateM σ) α} (h : OkAt Q s m) (hq : ∀ s', Q s' → Q' s') :
    OkAt Q' s m :=
  ⟨fun a s' e => hq s' (h.ok a s' e)⟩

/-- A step that establishes `R` on success, followed by one that
establishes `Q` from any state with `R`. -/
theorem bind {R : σ → Prop} {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    (hm : OkAt R s m) (hf : ∀ a s', R s' → OkAt Q s' (f a)) : OkAt Q s (m >>= f) :=
  of_wp <| Wp.bind.mpr <| Wp.mono hm.wp fun r s' h => by
    cases r with
    | ok a => exact (hf a s' (h a rfl)).wp
    | error e => intro _ he; cases he

/-- A step that reads `g s`, followed by one that establishes `Q` from this
state for what was read. -/
theorem bind_reads {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    {g : σ → Except ε α} (hr : Reads m g) (h : ∀ a, g s = .ok a → OkAt Q s (f a)) :
    OkAt Q s (m >>= f) :=
  of_wp <| Wp.bind.mpr <| (Wp.reads hr).mpr <| by
    cases hg : g s with
    | ok a => exact (h a hg).wp
    | error e => intro _ he; cases he

/-- A step that reads a value, always. -/
theorem bind_value {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β} {g : σ → α}
    (hr : Reads m (fun s => .ok (g s))) (h : OkAt Q s (f (g s))) : OkAt Q s (m >>= f) :=
  bind_reads hr fun _ e => by cases e; exact h

/-- A step that always fails. -/
theorem fails {m : ExceptT ε (StateM σ) α} {e : ε} (hr : Reads m (fun _ => .error e)) : OkAt Q s m :=
  ⟨fun _ _ h => by rw [hr s] at h; cases h⟩

theorem bind_fails {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β} {e : ε}
    (hr : Reads m (fun _ => .error e)) : OkAt Q s (m >>= f) :=
  bind_reads hr fun _ h => by cases h

/-- A step that leaves the state alone, whatever it returns. -/
theorem bind_ro {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β}
    (hro : ReadOnly m) (h : ∀ a, OkAt Q s (f a)) : OkAt Q s (m >>= f) :=
  bind (R := fun s' => s' = s) ⟨fun _ s' e => by
      have := hro.run s
      rw [e] at this
      exact this⟩
    (fun a s' e => e ▸ h a)

theorem bind_get {f : σ → ExceptT ε (StateM σ) β} (h : OkAt Q s (f s)) : OkAt Q s (get >>= f) :=
  ⟨h.ok⟩

theorem pure_bind {a : α} {f : α → ExceptT ε (StateM σ) β} (h : OkAt Q s (f a)) :
    OkAt Q s (Pure.pure a >>= f) := by
  rw [LawfulMonad.pure_bind]; exact h

theorem throw_bind {e : ε} {f : α → ExceptT ε (StateM σ) β} :
    OkAt Q s ((MonadExcept.throw e : ExceptT ε (StateM σ) α) >>= f) :=
  ⟨fun _ _ h => by cases h⟩

end OkAt

end Svm
