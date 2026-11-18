import Svm.Proof.Exits

namespace Svm.Machine

/-- A finite, syscall-free prefix. Unlike `ExitsIn`, this can stop at a
basic-block boundary and compose with the rest of the program. -/
inductive Steps (p : Program) : Nat → Machine → Machine → Prop where
  | refl (m) : Steps p 0 m m
  | next {m m₁ m₂ : Machine} {i : Instr} {n : Nat} :
      p.instrAt m.pc = some i → exec p m i = .next m₁ → Steps p n m₁ m₂ →
      Steps p (n+1) m m₂

namespace Steps

theorem trans {p : Program} {m m₁ m₂ : Machine} {n k : Nat}
    (a : Steps p n m m₁) (b : Steps p k m₁ m₂) : Steps p (n+k) m m₂ := by
  induction a with
  | refl => simpa using b
  | next hi he _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next hi he (ih b)

/-- Append a returning path to a verified execution prefix. -/
theorem then_exit {p : Program} {m m₁ m₂ : Machine} {n k : Nat}
    (prefixSteps : Steps p n m m₁) (tail : ExitsIn p k m₁ m₂) : ExitsIn p (n+k) m m₂ := by
  induction prefixSteps with
  | refl => simpa using tail
  | next hi he _ ih =>
    simpa only [Nat.succ_add, Nat.add_one] using ExitsIn.next hi he (ih tail)

/-- The prefix really executes in the metered interpreter, with exactly
`n` CUs consumed, before continuing with the remaining program. -/
theorem run {p : Program} {m m' : Machine} {n : Nat} (hx : Steps p n m m')
    {σ : Type} (h : SyscallHandler σ) (env : σ) :
    ∀ c, n ≤ c → Svm.run p h { m with cu := c } env =
      Svm.run p h { m' with cu := c-n } env := by
  induction hx with
  | refl => intro c _; simp
  | next hi he _ ih =>
    intro c hc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c-1, by omega⟩
    rename_i m₀ m₁ m₂ i n _
    have hst : step p { m₀ with cu := c'+1 } = .next { m₁ with cu := c' } := by
      rw [step_exec (c := c') rfl hi, he]; rfl
    rw [run_next hst, ih c' (by omega)]
    congr 2
    omega

end Steps
end Svm.Machine
