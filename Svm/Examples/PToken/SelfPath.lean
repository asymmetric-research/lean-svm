import Svm.Examples.PToken.SelfRefs

/-! The transfer branch reads back the duplicate's pointer from the stack
and compares it with the source pointer. -/
set_option Elab.async false

namespace Svm.Examples.PToken.SelfPath

structure TrailerRead {p : Program} (x : Input p) (m : Machine) : Prop extends x.At 368 m where
  tail : m.getReg 0 = trailer x.length
  source : m.getReg 4 = sourcePtr
  tag : m.getReg 5 = 3
  count : m.getReg 7 = 3
  length : m.getReg 9 = 9
  destination : m.mem.StackWord 2032 sourcePtr
  authority : m.mem.StackWord 2040 authorityPtr

private theorem read_trailer {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (entry : Pointers x m) :
    RunsTo p 10 m (TrailerRead x) := by
  obtain ⟨⟨pc, frame, outer, keep⟩, r0, r1, r7, dest, auth⟩ := entry
  obtain ⟨_, _, _, _, _, alen, ilen, tag, _⟩ := x.reads m.mem keep.input
  simp +ground only [base, authorityPtr, inputRegionStart, trailer] at alen ilen tag
  sbpf_path (code.block SelfCode.instruction) code.1 at 358 359 360 361 362 363 364 365 366 367 using
    [pc, r0, r1, alen, ilen, tag]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp +ground only [sbpf, pc, r7, frame, outer, keep, trailer]
  · exact dest
  · exact auth

structure TransferTag {p : Program} (x : Input p) (m : Machine) : Prop extends x.At 378 m where
  source : m.getReg 4 = sourcePtr
  count : m.getReg 7 = 3
  request : m.getReg 8 = trailer x.length+9
  destination : m.mem.StackWord 2032 sourcePtr
  authority : m.mem.StackWord 2040 authorityPtr

private theorem select_transfer {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (entry : TrailerRead x m) :
    RunsTo p 10 m (TransferTag x) := by
  obtain ⟨⟨pc, frame, outer, keep⟩, r0, r4, r5, r7, r9, dest, auth⟩ := entry
  sbpf_path (code.block SelfCode.instruction) code.1 at 368 369 370 371 372 373 374 375 376 377 using
    [pc, r0, r4, r5, r7, r9]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp +ground only [sbpf, pc, r4, r7, frame, outer, keep]
  · exact dest
  · exact auth

structure Parsed {p : Program} (x : Input p) (m : Machine) : Prop extends x.At 5774 m where
  state : m.getReg 1 = 1
  destination : m.getReg 3 = sourcePtr
  source : m.getReg 5 = sourcePtr
  count : m.getReg 7 = 3
  amount : m.getReg 8 = x.amount
  authority : m.mem.StackWord 2040 authorityPtr

private theorem same_account {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (entry : TransferTag x m) :
    RunsTo p 10 m (Parsed x) := by
  have room := entry.toAt.room
  obtain ⟨⟨pc, frame, outer, keep⟩, src, count, request, dest, auth⟩ := entry
  have reads := x.reads m.mem keep.input
  have size := reads.sourceLen
  have state := reads.state
  have amount := reads.amountAt
  simp +ground only [base, sourcePtr, inputRegionStart] at size state
  have address : m.getReg 10 + sx16 63472 = stackRegionStart+2032 := by rw [frame]; decide
  have read := dest.read p.memCfg (by decide) (Nat.le_trans (by decide) room)
  sbpf_path (code.block SelfCode.instruction) code.1 at 378 379 380 381 382 383 384 385 using
    [pc, src, request, size, state, amount]
  refine RunsTo.next_at (pc := 386) (by simp +ground [sbpf, pc])
    (CodeBlock.Matches.fetch (code.block SelfCode.instruction) code.1 (by decide) (by rfl) (by rfl))
    (exec_load_of_read p _ .q 3 10 63472 (addr := stackRegionStart+2032) (value := sourcePtr) ?_ ?_) ?_
  · simpa +ground only [sbpf] using address
  · exact read
  sbpf_path (code.block SelfCode.instruction) code.1 at 387 using [pc]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp +ground only [sbpf, count, frame, outer, keep]
  exact auth

theorem parse {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (entry : Pointers x m) :
    RunsTo p 30 m (Parsed x) :=
  (read_trailer code entry).bind fun _ h => (select_transfer code h).bind fun _ h => same_account code h

end Svm.Examples.PToken.SelfPath
