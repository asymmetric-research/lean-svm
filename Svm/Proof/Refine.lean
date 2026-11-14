import Svm.Proof.Exits

/-!
# Program refinement and equivalence

What a caller can observe of a successful program run is the return value
in r0, the memory (which holds the account data) and the compute units
left.  Registers other than r0 and the program counter are not observable.

`Refines P ref opt`: on every initial state satisfying `P`, whenever `ref`
succeeds, `opt` succeeds with the same return value and memory and at least
as many compute units left.  This is the theorem one wants for an optimized
program: it may only be cheaper.  Nothing is claimed for runs where `ref`
fails, e.g. where it runs out of budget and `opt` does not.

`Equivalent` is refinement in both directions, which forces equal compute
unit consumption.
-/

namespace Svm

/-- Equality of the observable part of two final machine states. -/
def ObsEq (a b : Machine) : Prop := a.getReg 0 = b.getReg 0 ∧ a.mem = b.mem

theorem ObsEq.refl (a : Machine) : ObsEq a a := ⟨rfl, rfl⟩
theorem ObsEq.symm {a b : Machine} (h : ObsEq a b) : ObsEq b a := ⟨h.1.symm, h.2.symm⟩
theorem ObsEq.trans {a b c : Machine} (h₁ : ObsEq a b) (h₂ : ObsEq b c) : ObsEq a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

def Refines (P : Machine → Prop) (ref opt : Program) : Prop :=
  ∀ (σ : Type) (h : SyscallHandler σ) (env env₁ : σ) (s s₁ : VmState), P s.toMachine →
    run ref h s env = .exit s₁ env₁ →
    ∃ s₂, run opt h s env = .exit s₂ env₁ ∧ ObsEq s₂.toMachine s₁.toMachine ∧ s₁.cu ≤ s₂.cu

def Equivalent (P : Machine → Prop) (a b : Program) : Prop :=
  Refines P a b ∧ Refines P b a

theorem Refines.refl (P : Machine → Prop) (p : Program) : Refines P p p :=
  fun _ _ _ _ _ s₁ _ hr => ⟨s₁, hr, ObsEq.refl _, Nat.le_refl _⟩

theorem Refines.trans {P : Machine → Prop} {a b c : Program}
    (h₁ : Refines P a b) (h₂ : Refines P b c) : Refines P a c := by
  intro σ h env env₁ s s₁ hP hr
  obtain ⟨s₂, hr₂, ho₂, hc₂⟩ := h₁ σ h env env₁ s s₁ hP hr
  obtain ⟨s₃, hr₃, ho₃, hc₃⟩ := h₂ σ h env env₁ s s₂ hP hr₂
  exact ⟨s₃, hr₃, ho₃.trans ho₂, Nat.le_trans hc₂ hc₃⟩

/-- Refinement from metering-free executions: it suffices to show that
whenever `ref` exits in `n₁` instructions, `opt` exits in at most `n₁`
with the same observables. -/
theorem refines_of_exitsIn {P : Machine → Prop} {ref opt : Program} (hns : ref.NoSyscalls)
    (hsim : ∀ m n₁ m₁, P m → ExitsIn ref n₁ m m₁ →
      ∃ n₂ m₂, ExitsIn opt n₂ m m₂ ∧ n₂ ≤ n₁ ∧ ObsEq m₂ m₁) :
    Refines P ref opt := by
  intro σ h env env₁ s s₁ hP hr
  obtain ⟨n₁, m₁, hx₁, hn₁, rfl, rfl⟩ := run_exit_inv hns h env s.cu s.toMachine s₁ env₁ hr
  obtain ⟨n₂, m₂, hx₂, hle, ho⟩ := hsim _ n₁ m₁ hP hx₁
  refine ⟨{ m₂ with cu := s.cu - n₂ }, hx₂.run h env₁ s.cu (by omega), ho, ?_⟩
  show s.cu - n₁ ≤ s.cu - n₂
  omega

/-- The common case: both programs always exit, and one exhibits the two
executions.  Determinism turns them into the simulation hypothesis. -/
theorem refines_of_exits {P : Machine → Prop} {ref opt : Program} (hns : ref.NoSyscalls)
    (hex : ∀ m, P m → ∃ n₁ m₁ n₂ m₂,
      ExitsIn ref n₁ m m₁ ∧ ExitsIn opt n₂ m m₂ ∧ n₂ ≤ n₁ ∧ ObsEq m₂ m₁) :
    Refines P ref opt := by
  apply refines_of_exitsIn hns
  intro m n₁ m₁ hP hx
  obtain ⟨n₁', m₁', n₂, m₂, hx₁, hx₂, hle, ho⟩ := hex m hP
  obtain ⟨rfl, rfl⟩ := hx.det hx₁
  exact ⟨n₂, m₂, hx₂, hle, ho⟩

end Svm
