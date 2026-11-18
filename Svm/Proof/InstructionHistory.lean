import Svm.Spec.Txn.Execute

/-! Compose instruction proofs over the runtime's top-level instruction
loop. Each precondition sees the actual accounts and compute units left by
the preceding instruction, with the original transaction-wide privileges. -/
namespace Svm

/-- A condition on the input to every instruction reached by the loop.
An instruction error or a modeling gap ends the sequence. -/
def EveryInstruction (env : ExecEnv) (tx : Txn) (writable : Array Bool)
    (condition : TxnCtx → Nat → Nat → CompiledInstr → Prop) (t : TxnCtx) (cu i : Nat) : Nat → Prop
  | 0 => True
  | fuel + 1 =>
    match tx.instrs[i]? with
    | none => True
    | some ix =>
      let out := executeTopLevel env t (tx.instrInfo writable ix) cu i
      condition t cu i ix ∧ (out.unmodelled = none → out.result = .ok () →
        EveryInstruction env tx writable condition out.txn out.cu (i+1) fuel)

/-- Construct coverage from executable checks of individual instruction
inputs. The callback can decline an input by returning `none`. A successful
result carries the proof for the same states visited by `runInstructions`. -/
def EveryInstruction.check? (env : ExecEnv) (tx : Txn) (writable : Array Bool)
    {condition : TxnCtx → Nat → Nat → CompiledInstr → Prop}
    (certify : ∀ t cu i ix, Option (PLift (condition t cu i ix))) (t : TxnCtx) (cu i : Nat) :
    (fuel : Nat) → Option (PLift (EveryInstruction env tx writable condition t cu i fuel))
  | 0 => some ⟨True.intro⟩
  | fuel+1 =>
    match slot : tx.instrs[i]? with
    | none => some ⟨by simp [EveryInstruction, slot]⟩
    | some ix => do
      let ⟨current⟩ ← certify t cu i ix
      if last : fuel = 0 then
        return ⟨by subst fuel; simp [EveryInstruction, slot, current]⟩
      let out := executeTopLevel env t (tx.instrInfo writable ix) cu i
      match gap : out.unmodelled, result : out.result with
      | none, .ok () =>
        let ⟨rest⟩ ← EveryInstruction.check? env tx writable certify out.txn out.cu (i+1) fuel
        return ⟨by simpa only [EveryInstruction, slot] using And.intro current (fun _ _ => rest)⟩
      | some _, _ =>
        return ⟨by
          simp only [EveryInstruction, slot]
          exact ⟨current, fun h => by change out.unmodelled = none at h; rw [gap] at h; contradiction⟩⟩
      | none, .error _ =>
        return ⟨by
          simp only [EveryInstruction, slot]
          exact ⟨current, fun _ h => by change out.result = .ok () at h; rw [result] at h; contradiction⟩⟩

/-- Extract an input property from each covered instruction at its own starting state. -/
theorem EveryInstruction.imp {env : ExecEnv} {tx : Txn} {writable : Array Bool}
    {C D : TxnCtx → Nat → Nat → CompiledInstr → Prop} {t : TxnCtx} {cu i fuel : Nat}
    (covered : EveryInstruction env tx writable C t cu i fuel)
    (implies : ∀ t cu i ix, C t cu i ix → D t cu i ix) :
    EveryInstruction env tx writable D t cu i fuel := by
  induction fuel generalizing t cu i with
  | zero => trivial
  | succ fuel ih =>
    cases slot : tx.instrs[i]? with
    | none => simp [EveryInstruction, slot]
    | some ix =>
      simp only [EveryInstruction, slot] at covered ⊢
      exact ⟨implies _ _ _ _ covered.1, fun gap ok => ih (covered.2 gap ok)⟩

/-- If each covered instruction returns successfully and preserves the
invariant, the actual loop finishes with it and reports neither an error nor
a modeling gap. The invariant can depend on the instruction index and remaining compute units. -/
theorem EveryInstruction.preserves {env : ExecEnv} {tx : Txn} {writable : Array Bool}
    {condition : TxnCtx → Nat → Nat → CompiledInstr → Prop} {P : Nat → TxnCtx → Nat → Prop}
    {t : TxnCtx} {cu i fuel : Nat} (range : i + fuel ≤ tx.instrs.size)
    (covered : EveryInstruction env tx writable condition t cu i fuel) (pre : P i t cu)
    (step : ∀ t cu i ix, tx.instrs[i]? = some ix → condition t cu i ix → P i t cu →
      let out := executeTopLevel env t (tx.instrInfo writable ix) cu i
      out.unmodelled = none ∧ out.result = .ok () ∧ P (i+1) out.txn out.cu) :
    let result := runInstructions env tx writable t cu i fuel
    P (i+fuel) result.1 result.2.1 ∧ result.2.2.1 = none ∧ result.2.2.2 = none := by
  induction fuel generalizing t cu i with
  | zero => exact ⟨pre, rfl, rfl⟩
  | succ fuel ih =>
    have room : i < tx.instrs.size := by omega
    let ix := tx.instrs[i]
    have slot : tx.instrs[i]? = some ix := by simp [ix, room]
    simp only [EveryInstruction, slot] at covered
    obtain ⟨gap, ok, post⟩ := step t cu i ix slot covered.1 pre
    simp only [runInstructions, slot, gap, ok]
    exact (show i + (fuel + 1) = (i+1) + fuel by omega) ▸
      ih (by omega) (covered.2 gap ok) post

end Svm
