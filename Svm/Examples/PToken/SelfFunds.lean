import Svm.Examples.PToken.SelfPath

/-! The self-transfer handler checks the balance and authority with both
token arguments pointing at the same record. -/
set_option Elab.async false

namespace Svm.Examples.PToken.SelfPath

structure Args {p : Program} (x : Input p) (pc : Nat) (m : Machine) : Prop extends x.At pc m where
  destination : m.getReg 3 = sourcePtr
  source : m.getReg 5 = sourcePtr
  amount : m.getReg 8 = x.amount

structure BalanceRead {p : Program} (x : Input p) (m : Machine) : Prop extends Args x 5778 m where
  balance : m.getReg 1 = x.balance
  authority : m.mem.StackWord 2040 authorityPtr

private theorem read_balance {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (parsed : Parsed x m) :
    RunsTo p 4 m (BalanceRead x) := by
  have room := parsed.toAt.room
  obtain ⟨⟨pc, frame, outer, keep⟩, state, r3, r5, count, r8, auth⟩ := parsed
  let counted := m.mem.store ⟨.stack, 1976⟩ 8 3
  have next : Memory.StackOnly x.initial counted := keep.store ..
  have balance := (x.reads counted next.input).balanceAt
  have mapped := m.mem.translate_first_stack p.memCfg 1976 8 true (by decide) (by omega)
  simp +ground only [counted, sourcePtr, base, inputRegionStart, stackRegionStart] at balance mapped
  sbpf_path (code.block SelfCode.funds) code.1 at 5774 5775 5776 5777 using
    [pc, frame, mapped, count, state, r5, balance]
  apply RunsTo.done
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals simp +ground only [sbpf, pc, frame, outer, r3, r5, r8]
  · exact next
  · exact auth.store_away 1976 8 3 (Or.inr (by decide))

structure Funded {p : Program} (x : Input p) (m : Machine) : Prop extends Args x 415 m where
  authority : m.mem.StackWord 2040 authorityPtr

private theorem check_balance {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (h : BalanceRead x m)
    (enough : x.amount ≤ x.balance) : RunsTo p 2 m (Funded x) := by
  have room := h.toAt.room
  obtain ⟨⟨⟨pc, frame, outer, keep⟩, r3, r5, r8⟩, r1, auth⟩ := h
  have mapped := m.mem.translate_first_stack p.memCfg 2008 8 true (by decide) (by omega)
  simp +ground only [stackRegionStart] at mapped
  sbpf_path (code.block SelfCode.funds) code.1 at 5778 5779 using [pc, frame, mapped, r1, r8, enough]
  apply RunsTo.done
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp +ground only [sbpf, frame, outer, r3, r5, r8]
  · exact keep.store 2008 8 x.balance
  · exact auth.store_away 2008 8 x.balance (Or.inr (by decide))

theorem to_funded {p : Program} {x : Input p} {m : Machine} (code : SelfCode.Matches p) (parsed : Parsed x m)
    (enough : x.amount ≤ x.balance) : RunsTo p 6 m (Funded x) :=
  (read_balance code parsed).bind fun _ h => check_balance code h enough

end Svm.Examples.PToken.SelfPath
