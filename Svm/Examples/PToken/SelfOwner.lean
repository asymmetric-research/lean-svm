import Svm.Examples.PToken.SelfFunds

/-! Owner authentication on the shared-record branch. Each cut retains the
shared pointer while the program compares the owner's four key words. -/
set_option Elab.async false

namespace Svm.Examples.PToken.SelfPath

structure OwnerCheck {p : Program} (x : Input p) (m : Machine) : Prop extends Args x 4122 m where
  authority : m.getReg 0 = authorityPtr
  firstWord : m.getReg 1 = loadLE64 x.owner.bytes 0 8
  token : m.getReg 4 = sourcePtr

private theorem authority_record {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (h : Funded x m) :
    RunsTo p 7 m (OwnerCheck x) := by
  have room := h.toAt.room
  obtain ⟨⟨⟨pc, frame, outer, keep⟩, r3, r5, r8⟩, auth⟩ := h
  have rd := x.reads m.mem keep.input
  have first := rd.authKey.pubkey.1
  obtain ⟨flag, flagRead, inactive⟩ := rd.delegate
  simp +ground only [sourcePtr, authorityPtr, base, inputRegionStart] at first flagRead
  have address : m.getReg 10 + sx16 63480 = stackRegionStart+2040 := by rw [frame]; decide
  have read := auth.read p.memCfg (by decide) (Nat.le_trans (by decide) room)
  sbpf_path (code.block SelfCode.authority) code.1 at 415 416 using [pc, frame]
  refine RunsTo.next_at (pc := 417) (by simp +ground [sbpf, pc])
    (CodeBlock.Matches.fetch (code.block SelfCode.authority) code.1 (by decide) (by rfl) (by rfl))
    (exec_load_of_read p _ .q 0 10 63480 (addr := stackRegionStart+2040) (value := authorityPtr) ?_ ?_) ?_
  · simpa +ground only [sbpf] using address
  · exact read
  sbpf_path (code.block SelfCode.authority) code.1 at 418 419 420 421 using [pc, r5, first, flagRead, inactive]
  apply RunsTo.done
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp +ground only [sbpf, frame, outer, keep, r3, r5, r8]

structure OwnerMatched {p : Program} (x : Input p) (m : Machine) : Prop extends Args x 5007 m where
  authority : m.getReg 0 = authorityPtr

private theorem owner_matches {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (h : OwnerCheck x m)
    (single : x.length ≠ 355) : RunsTo p 15 m (OwnerMatched x) := by
  obtain ⟨⟨⟨pc, frame, outer, keep⟩, r3, r5, r8⟩, r0, r1, r4⟩ := h
  have rd := x.reads m.mem keep.input
  obtain ⟨_, a1, a2, a3⟩ := rd.authKey.pubkey
  obtain ⟨s0, s1, s2, s3⟩ := rd.tokenOwner.pubkey
  have len := rd.authorityLen
  simp +ground only [base, sourcePtr, authorityPtr, inputRegionStart] at a1 a2 a3 s0 s1 s2 s3 len
  sbpf_path (code.block SelfCode.owner) code.1 at 4122 4123 4124 4125 4126 4127 using [pc, r0, r1, r4, s0, a1, s1]
  sbpf_path (code.block SelfCode.owner) code.1 at 4128 4129 4130 4131 4132 4133 4134 4135 4136 using
    [pc, r0, r4, s2, a2, s3, a3, len, single]
  apply RunsTo.done
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩ <;> simp +ground only [sbpf, frame, outer, keep, r0, r3, r5, r8]

structure Endpoints {p : Program} (x : Input p) (pc : Nat) (m : Machine) : Prop extends x.At pc m where
  destination : m.getReg 3 = sourcePtr
  source : m.getReg 4 = sourcePtr

private theorem signed {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (h : OwnerMatched x m) :
    RunsTo p 3 m (fun s => Endpoints x 5010 s ∧ s.getReg 8 = x.amount) := by
  obtain ⟨⟨⟨pc, frame, outer, keep⟩, r3, r5, r8⟩, r0⟩ := h
  have signer := (x.reads m.mem keep.input).signed
  simp +ground only [base, authorityPtr, inputRegionStart] at signer
  sbpf_path (code.block SelfCode.signature) code.1 at 5007 5008 5009 using [pc, r0, r5, signer]
  apply RunsTo.done
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp +ground only [sbpf, pc, frame, outer, keep, r3, r8]

private theorem no_debit {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p)
    (h : Endpoints x 5010 m) (amt : m.getReg 8 = x.amount) :
    RunsTo p (if x.amount = 0 then 1 else 2) m (Endpoints x 5532) := by
  obtain ⟨⟨pc, frame, outer, keep⟩, r3, r4⟩ := h
  by_cases zero : x.amount = 0
  · rw [ite_eq_left zero]
    sbpf_path (code.block SelfCode.signature) code.1 at 5010 using [pc, amt, zero]
    apply RunsTo.done
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp +ground only [sbpf, frame, outer, keep, r3, r4]
  · rw [ite_eq_right zero]
    sbpf_path (code.block SelfCode.signature) code.1 at 5010 5011 using [pc, amt, zero, r3, r4]
    apply RunsTo.done
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp +ground only [sbpf, frame, outer, keep, r3, r4]

theorem authorize {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (h : Funded x m)
    (single : x.length ≠ 355) : RunsTo p (25 + if x.amount = 0 then 1 else 2) m (Endpoints x 5532) := by
  obtain ⟨mid, steps, endpoints, amount⟩ := (authority_record code h).bind fun _ owner =>
    (owner_matches code owner single).bind fun _ matched => signed code matched
  obtain ⟨last, rest, result⟩ := no_debit code endpoints amount
  exact ⟨last, steps.trans rest, result⟩

end Svm.Examples.PToken.SelfPath
