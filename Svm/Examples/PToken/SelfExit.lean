import Svm.Examples.PToken.SelfOwner
import Svm.Examples.PToken.ZeroTransfer

/-! Both runtime-owner checks read the same account header. The successful
exit leaves all serialized accounts and the allocation counter untouched. -/
namespace Svm.Examples.PToken.SelfPath

private theorem source_owner {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p)
    (h : Endpoints x 5532 m) : RunsTo p 12 m (fun s => x.At 5548 s ∧ s.getReg 3 = sourcePtr) := by
  obtain ⟨⟨pc, frame, outer, keep⟩, r3, r4⟩ := h
  obtain ⟨w0, w1, w2, w3⟩ := OwnerPath.token_owner_reads (x.reads m.mem keep.input).programOwner
  simp +ground only [sourcePtr, base, inputRegionStart] at w0 w1 w2 w3
  sbpf_path (code.block SelfCode.tokenOwner) code.1 at 5532 5533 5535 5536 5537 5539
    5540 5541 5543 5544 5545 5547 using [pc, r4, w0, w1, w2, w3]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp +ground only [sbpf, pc, frame, outer, keep, r3]

private theorem destination_owner {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p)
    (entry : x.At 5548 m) (r3 : m.getReg 3 = sourcePtr) :
    RunsTo p 13 m (fun s => x.At 3798 s ∧ s.getReg 0 = 0) := by
  obtain ⟨pc, frame, outer, keep⟩ := entry
  obtain ⟨w0, w1, w2, w3⟩ := OwnerPath.token_owner_reads (x.reads m.mem keep.input).programOwner
  simp +ground only [sourcePtr, base, inputRegionStart] at w0 w1 w2 w3
  sbpf_path (code.block SelfCode.tokenOwner) code.1 at 5548 5549 5551 5552 5553 5555
    5556 5557 5559 5560 5561 5562 5564 using [pc, r3, w0, w1, w2, w3]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp +ground only [sbpf, frame, outer, keep]

/-- The metered length of the ELF self-transfer path. -/
def units (amount : U64) : Nat := if amount = 0 then 124 else 125

theorem exit {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (entry : x.At 225 m)
    (baseReg : m.getReg 1 = base) (enough : x.amount ≤ x.balance) (single : x.length ≠ 355) :
    ∃ last, ExitsIn p (units x.amount) m last ∧ last.getReg 0 = 0 ∧ Memory.StackOnly x.initial last.mem := by
  obtain ⟨funded, prefixSteps, h⟩ := (resolve code entry baseReg).bind fun _ ptrs =>
    (parse code ptrs).bind fun _ parsed => to_funded code parsed enough
  obtain ⟨checked, ownerSteps, owners⟩ := authorize code h single
  obtain ⟨last, checks, atExit, status⟩ := (source_owner code owners).bind fun _ ⟨pc, ptr⟩ => destination_owner code pc ptr
  have returned : ExitsIn p 1 last last := ExitsIn.exit_at atExit.pcEq
    (CodeBlock.Matches.fetch (code.block SelfCode.exit) code.1 (by decide) (by rfl) (by rfl))
    (by change exec p last .exit = _; simp [exec, atExit.frames])
  have path := ((prefixSteps.trans ownerSteps).trans checks).then_exit returned
  refine ⟨last, ?_, status, atExit.scratch⟩
  by_cases zero : x.amount = 0 <;> simpa only [units, zero, ite_true, ite_false] using path

end Svm.Examples.PToken.SelfPath
