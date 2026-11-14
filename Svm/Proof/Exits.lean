import Svm.Proof.Basic

/-!
# Metering-free execution

`ExitsIn p n m m'`: started in machine state `m`, the program returns from
its outermost frame in state `m'` after executing exactly `n` instructions,
none of which is a syscall.

The relation does not mention compute units.  The two adequacy theorems
connect it to `run`:

* `ExitsIn.run`: with at least `n` units the run exits in `m'` and has
  `n` fewer units left;
* `run_exit_inv`: for a program without syscalls, every successful run
  arises this way.

So reasoning about a program splits into *what it computes and in how many
instructions* (here) and *whether the budget suffices* (arithmetic).

Syscalls are not covered yet (milestone M3 extends the relation with a
handler and a cost).
-/

namespace Svm

inductive ExitsIn (p : Program) : Nat → Machine → Machine → Prop where
  | exit {m m' : Machine} {i : Instr} :
      p.instrAt m.pc = some i → exec p m i = .exit m' → ExitsIn p 1 m m'
  | next {m m₁ m' : Machine} {i : Instr} {n : Nat} :
      p.instrAt m.pc = some i → exec p m i = .next m₁ → ExitsIn p n m₁ m' →
      ExitsIn p (n + 1) m m'

namespace ExitsIn

theorem pos {p : Program} {n : Nat} {m m' : Machine} (h : ExitsIn p n m m') : 0 < n := by
  cases h <;> omega

/-- Execution is deterministic. -/
theorem det {p : Program} {n k : Nat} {m a b : Machine}
    (h₁ : ExitsIn p n m a) (h₂ : ExitsIn p k m b) : n = k ∧ a = b := by
  induction h₁ generalizing k b with
  | exit hi he =>
    cases h₂ with
    | exit hi' he' =>
      rw [hi] at hi'; cases hi'
      rw [he] at he'; cases he'
      exact ⟨rfl, rfl⟩
    | next hi' he' _ =>
      rw [hi] at hi'; cases hi'
      rw [he] at he'; cases he'
  | next hi he _ ih =>
    cases h₂ with
    | exit hi' he' =>
      rw [hi] at hi'; cases hi'
      rw [he] at he'; cases he'
    | next hi' he' rest =>
      rw [hi] at hi'; cases hi'
      rw [he] at he'; cases he'
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

/-- Soundness: enough compute units make the run exit. -/
theorem run {σ : Type} {p : Program} {n : Nat} {m m' : Machine} (hx : ExitsIn p n m m')
    (h : SyscallHandler σ) (env : σ) :
    ∀ c, n ≤ c → Svm.run p h { m with cu := c } env = .exit { m' with cu := c - n } env := by
  induction hx with
  | exit hi he =>
    intro c hc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    apply run_exit
    rw [step_exec (c := c') rfl hi, he]
    rfl
  | next hi he _ ih =>
    intro c hc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rename_i m₀ m₁ m₂ i n _
    have hst : step p { m₀ with cu := c' + 1 } = .next { m₁ with cu := c' } := by
      rw [step_exec (c := c') rfl hi, he]; rfl
    rw [run_next hst, ih c' (by omega)]
    congr 2
    omega

end ExitsIn

/-- The program registers no syscalls. -/
def Program.NoSyscalls (p : Program) : Prop := ∀ k, p.isSyscall k = false

theorem exec_ne_syscall {p : Program} (hns : p.NoSyscalls) (m : Machine) (i : Instr)
    (k : U32) (m' : Machine) : exec p m i ≠ .syscall k m' := by
  intro h
  cases i <;> simp only [exec] at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (simp_all [Program.NoSyscalls]; done)

/-- Completeness: a successful run of a syscall-free program is an
`ExitsIn` execution within budget. -/
theorem run_exit_inv {σ : Type} {p : Program} (hns : p.NoSyscalls) (h : SyscallHandler σ)
    (env : σ) :
    ∀ (c : Nat) (m : Machine) (s₁ : VmState) (env₁ : σ),
      run p h { m with cu := c } env = .exit s₁ env₁ →
      ∃ n m', ExitsIn p n m m' ∧ n ≤ c ∧ s₁ = { m' with cu := c - n } ∧ env₁ = env := by
  intro c
  induction c with
  | zero =>
    intro m s₁ env₁ hr
    rw [run_fault (step_zero rfl)] at hr
    cases hr
  | succ c ih =>
    intro m s₁ env₁ hr
    cases hi : p.instrAt m.pc with
    | none =>
      obtain ⟨f, s', hf⟩ := step_no_instr (p := p) (s := { m with cu := c + 1 }) hi
      rw [run_fault hf] at hr
      cases hr
    | some i =>
      have hst : step p { m with cu := c + 1 } = (exec p m i).withCu m c :=
        step_exec rfl hi
      cases he : exec p m i with
      | fault f =>
        rw [he] at hst
        rw [run_fault (show step p _ = .fault f { m with cu := c } from hst)] at hr
        cases hr
      | syscall k m' => exact absurd he (exec_ne_syscall hns m i k m')
      | exit m' =>
        rw [he] at hst
        rw [run_exit (show step p _ = .exit { m' with cu := c } from hst)] at hr
        cases hr
        exact ⟨1, m', .exit hi he, by omega, by simp, rfl⟩
      | next m₁ =>
        rw [he] at hst
        rw [run_next (show step p _ = .next { m₁ with cu := c } from hst)] at hr
        obtain ⟨n, m', hx, hn, rfl, rfl⟩ := ih m₁ s₁ env₁ hr
        exact ⟨n + 1, m', .next hi he hx, by omega, by simp, rfl⟩

end Svm
