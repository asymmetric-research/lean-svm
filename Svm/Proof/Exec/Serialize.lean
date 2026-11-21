import Svm.Proof.AlignedInput
import Svm.Proof.Lib.Post

/-!
# Without address space adjustments there are no account regions

`Serialize.run_regions`: when `virtual_address_space_adjustments` is off,
serialization produces one region for the whole buffer and none that maps
an account.  The serializer is a loop in `Except`, followed with `Post`
(`Svm/Proof/Lib/Post.lean`).
-/

namespace Svm

namespace Serialize
theorem writeAccount_regions (cfg : SerializeCfg) (s : St) (i : Nat) (data : ByteArray) (v1 c : Bool)
    (h : cfg.vasAdjust = false) : (writeAccount cfg s i data v1 c).1.regions = s.regions := by
  unfold writeAccount
  simp only [h, Bool.not_false, ite_true]
  split <;> rfl

theorem push_regions (s : St) (b : ByteArray) : (s.push b).regions = s.regions := rfl

theorem pushRegion_none (s : St) (bufOff sz reserved : Nat) (w direct : Bool) (h : s.regions = #[]) :
    ∀ d ∈ (s.pushRegion bufOff sz reserved w none direct).regions, d.account = none := by
  intro d hd
  simp only [St.pushRegion, h, Array.mem_push, Array.not_mem_empty, false_or] at hd
  rw [hd]

theorem run_regions (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo) (v0 : Bool)
    (h : cfg.vasAdjust = false) :
    Post (fun sr => ∀ d ∈ sr.regions, d.account = none) (run cfg t instr v0) := by
  unfold run writeParameters
  dsimp only
  split
  · exact ⟨fun a ha => by cases ha⟩
  split
  · refine Post.bind (fun b => b.1.regions = #[]) ?_ ?_
    · apply Post.forIn_range
      · intro i b hb
        repeat' split
        all_goals first
          | exact Post.throw _
          | (apply Post.pure
             simp only [Post.stepVal, push_regions, writeAccount_regions _ _ _ _ _ _ h, hb])
      · rfl
    · intro b hb
      split
      · refine Post.bind (fun s => s.regions = #[]) ?_ ?_
        · apply Post.forIn_range
          · intro i s hs
            apply Post.pure
            simp only [Post.stepVal, push_regions, hs]
          · simp only [push_regions, hb]
        · intro s hs
          exact Post.pure (pushRegion_none _ _ _ _ _ _ hs)
      · exact Post.pure (pushRegion_none _ _ _ _ _ _ (by simp only [push_regions, hb]))
  · exact Post.throw _

end Serialize
end Svm
