import Svm.Proof.Stack
import Svm.Examples.PToken.SelfCode
import Svm.Examples.PToken.SelfInput

/-! The generic entrypoint builds a three-pointer table on the VM stack.
The duplicate reads an earlier pointer. It never receives independent data. -/
set_option Elab.async false

namespace Svm.Examples.PToken.SelfPath

abbrev fp : U64 := stackRegionStart + 4096

structure Input (p : Program) where
  initial : Memory
  length : U64
  amount : U64
  balance : U64
  owner : Pubkey
  stackRoom : 4096 ≤ initial.stack.size
  reads : ∀ m : Memory, m.input = initial.input → Reads p m length amount balance owner

structure Input.At {p : Program} (x : Input p) (pc : Nat) (m : Machine) : Prop where
  pcEq : m.pc = pc
  framePointer : m.getReg 10 = fp
  frames : m.frames = []
  scratch : Memory.StackOnly x.initial m.mem

theorem Input.At.room {p : Program} {x : Input p} {pc : Nat} {m : Machine} (atPc : x.At pc m) :
    4096 ≤ m.mem.stack.size := atPc.scratch.size ▸ x.stackRoom

/-- Control enters the generic account parser because argument one is a duplicate. -/
theorem select {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (entry : x.At 225 m)
    (r1 : m.getReg 1 = base) :
    RunsTo p 10 m (fun s => x.At 348 s ∧ s.getReg 0 = sourcePtr ∧ s.getReg 1 = base ∧ s.getReg 7 = 3) := by
  obtain ⟨pc, frame, outer, scratch⟩ := entry
  obtain ⟨countByte, count, sourceLen, dup, _⟩ := x.reads m.mem scratch.input
  simp +ground only [base, inputRegionStart] at countByte count sourceLen dup
  sbpf_path (code.block OwnerCode.entry) code.1 at 225 226 using [pc, r1, countByte]
  sbpf_path (code.block OwnerCode.headers) code.1 at 336 337 338 339 using [pc, r1, sourceLen, dup]
  sbpf_path (code.block SelfCode.table) code.1 at 344 345 346 347 using [pc, r1, count]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp +ground [sbpf, frame, outer, scratch, r1, sourcePtr]

/-- Save the original source pointer at the first table entry. -/
theorem first_ref {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (entry : x.At 348 m)
    (r0 : m.getReg 0 = sourcePtr) (r1 : m.getReg 1 = base) (r7 : m.getReg 7 = 3) :
    RunsTo p 15 m (fun s => x.At 5686 s ∧ s.getReg 0 = sourcePtr ∧ s.getReg 1 = base+10512 ∧
      s.getReg 2 = stackRegionStart+2024 ∧ s.getReg 3 = 0 ∧ s.getReg 7 = 3 ∧ s.mem.StackWord 2024 sourcePtr) := by
  have room := entry.room
  obtain ⟨pc, frame, outer, keep⟩ := entry
  let next := m.mem.store ⟨.stack,2024⟩ 8 sourcePtr
  have mapped := m.mem.translate_first_stack p.memCfg 2024 8 true (by decide) (by omega)
  have keep' : Memory.StackOnly x.initial next := keep.store ..
  have word : next.StackWord 2024 sourcePtr := Memory.stackWord_store _ _ _ (by omega)
  obtain ⟨_, _, sourceLen, dup, _⟩ := x.reads next keep'.input
  simp +ground only [next, base, sourcePtr, inputRegionStart] at sourceLen dup
  simp +ground only [stackRegionStart] at mapped
  sbpf_path (code.block SelfCode.table) code.1 at 348 349 350 351 352 353 354 using
    [pc, r0, r1, r7, frame, mapped, sourceLen]
  sbpf_path (code.block SelfCode.countCase) code.1 at 3610 3611 3612 3613 using [pc, r7, frame]
  sbpf_path (code.block SelfCode.three) code.1 at 3702 3703 using [pc, r7]
  sbpf_path (code.block SelfCode.secondArg) code.1 at 3841 3842 using [pc, dup]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +ground [sbpf, r0, r7, frame, outer, sourcePtr, fp, base, stackRegionStart, inputRegionStart] <;>
    first | exact keep' | exact word

/-- The second stack-table slot is the original source pointer. The third
contains the address of the separate authority record. -/
structure Pointers {p : Program} (x : Input p) (m : Machine) : Prop extends x.At 358 m where
  sourceReg : m.getReg 0 = sourcePtr
  authorityReg : m.getReg 1 = authorityPtr
  count : m.getReg 7 = 3
  destination : m.mem.StackWord 2032 sourcePtr
  authority : m.mem.StackWord 2040 authorityPtr

structure Copied {p : Program} (x : Input p) (m : Machine) : Prop extends x.At 5692 m where
  source : m.getReg 0 = sourcePtr
  cursor : m.getReg 1 = base+10512
  table : m.getReg 2 = stackRegionStart+2024
  count : m.getReg 7 = 3
  alias : m.mem.StackWord 2032 sourcePtr

/-- Duplicate marker zero selects the first saved pointer. -/
theorem copy_ref {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (entry : x.At 5686 m)
    (r0 : m.getReg 0 = sourcePtr) (r1 : m.getReg 1 = base+10512) (r2 : m.getReg 2 = stackRegionStart+2024)
    (r3 : m.getReg 3 = 0) (r7 : m.getReg 7 = 3) (saved : m.mem.StackWord 2024 sourcePtr) :
    RunsTo p 6 m (Copied x) := by
  have room := entry.room
  obtain ⟨pc, frame, outer, keep⟩ := entry
  have source := saved.read p.memCfg (by decide) (by omega)
  have mapped := m.mem.translate_first_stack p.memCfg 2032 8 true (by decide) (by omega)
  simp +ground only [sourcePtr, base, inputRegionStart, stackRegionStart] at source mapped
  sbpf_path (code.block SelfCode.copyRef) code.1 at 5686 5687 5688 5689 5690 5691 using
    [pc, r2, r3, frame, source, mapped]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp +ground only [sbpf, pc, r0, r1, r2, r7, frame, outer]
  · exact keep.store 2032 8 sourcePtr
  · exact Memory.stackWord_store m.mem 2032 sourcePtr (by omega)

/-- Record the authority without disturbing the aliased destination pointer. -/
theorem save_authority {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (entry : Copied x m) :
    RunsTo p 5 m (Pointers x) := by
  have room := entry.toAt.room
  obtain ⟨⟨pc, frame, outer, keep⟩, r0, r1, r2, r7, dest⟩ := entry
  have mapped := m.mem.translate_first_stack p.memCfg 2040 8 true (by decide) (by omega)
  have marker := (x.reads m.mem keep.input).authority
  simp +ground only [authorityPtr, base, inputRegionStart, stackRegionStart] at mapped marker
  sbpf_path (code.block SelfCode.copyRef) code.1 at 5692 5693 5694 using [pc, r1, marker]
  sbpf_path (code.block SelfCode.thirdArg) code.1 at 3850 3851 using [pc, r1, r2, mapped]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp +ground only [sbpf, r0, r7, frame, outer]
  · exact keep.store 2040 8 authorityPtr
  · exact dest.store_away 2040 8 authorityPtr (Or.inl (by decide))
  · exact Memory.stackWord_store m.mem 2040 authorityPtr (by omega)

/-- Reconstruct the three account pointers from the serialized duplicate marker. -/
theorem resolve {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p)
    (entry : x.At 225 m) (baseReg : m.getReg 1 = base) : RunsTo p 36 m (Pointers x) :=
  (select code entry baseReg).bind fun _ ⟨atPc, src, base, count⟩ =>
  (first_ref code atPc src base count).bind fun _ ⟨atPc, src, cur, table, marker, count, saved⟩ =>
  (copy_ref code atPc src cur table marker count saved).bind fun _ copied => save_authority code copied

end Svm.Examples.PToken.SelfPath
