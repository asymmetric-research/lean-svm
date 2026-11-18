import Svm.Proof.Code
import Svm.Proof.Sym
import Svm.Proof.Steps
import Svm.Proof.Memory

/-! Prove finite paths with an ordinary postcondition at a program boundary.
Reads retain the VM's address translation and access checks. -/
namespace Svm

theorem exec_load_read (p : Program) (m : Machine) (sz : MemSz) (dst base : Reg) (off : U16) :
    exec p m (.load sz dst base off) =
      let addr := m.getReg base + sx16 off
      match m.mem.read? p.memCfg addr sz.bytes with
      | some v => .next ((m.setReg dst v).advance)
      | none => .fault (.accessViolation addr sz.bytes false) := by
  simp only [exec, Memory.read?]
  split <;> simp_all

/-- A resolved virtual address and a successful memory read determine the
load's next state. Keeping the address equation separate also works for
negative frame-pointer offsets that wrap in unsigned arithmetic. -/
theorem exec_load_of_read (p : Program) (m : Machine) (sz : MemSz) (dst base : Reg) (off : U16)
    {addr value : U64} (address : m.getReg base + sx16 off = addr)
    (read : m.mem.read? p.memCfg addr sz.bytes = some value) :
    exec p m (.load sz dst base off) = .next ((m.setReg dst value).advance) := by
  simp only [exec_load_read, address, read]

/-- An in-bounds store has the effect of its resolved physical location.
The translation itself discharges the runtime's potential-growth branch. -/
theorem exec_store_translated (p : Program) (m : Machine) (sz : MemSz) (dst : Reg) (off : U16) (src : Operand)
    {loc : Loc} (mapped : m.mem.translate p.memCfg (m.getReg dst + sx16 off) sz.bytes true = some loc) :
    exec p m (.store sz dst off src) = .next ((m.setMem (m.mem.store loc sz.bytes (src.sx m))).advance) := by
  simp only [exec, Memory.growForWrite_eq_of_translate mapped, mapped]

/-- A double-word immediate consumes a second word from the matched code. -/
theorem exec_lddw_at {p : Program} {m : Machine} {pc : Nat} (atPc : m.pc = pc)
    {high : U64} (word : p.text[pc+1]? = some high) (dst : Reg) (low : U32) :
    exec p m (.lddw dst low) =
      .next ((m.setReg dst (zx32 low ||| (zx32 (RawInstr.ofWord high).imm <<< 32))).advance 2) := by
  simp only [exec, atPc, word]

/-- A successful prefix of exactly `n` instructions ending in a state satisfying `post`. -/
def RunsTo (p : Program) (n : Nat) (m : Machine) (post : Machine → Prop) : Prop :=
  ∃ stop, Machine.Steps p n m stop ∧ post stop

theorem RunsTo.done {p : Program} {m : Machine} {post : Machine → Prop} (h : post m) :
    RunsTo p 0 m post := ⟨m, .refl m, h⟩

theorem RunsTo.next_at {p : Program} {n pc : Nat} {m m₁ : Machine} {i : Instr} {post : Machine → Prop}
    (atPc : m.pc = pc) (fetch : p.instrAt pc = some i) (step : exec p m i = .next m₁)
    (tail : RunsTo p n m₁ post) : RunsTo p (n+1) m post := by
  obtain ⟨stop, path, result⟩ := tail
  exact ⟨stop, .next (atPc ▸ fetch) step path, result⟩

theorem RunsTo.bind {p : Program} {n k : Nat} {m : Machine} {cut post : Machine → Prop}
    (first : RunsTo p n m cut) (next : ∀ mid, cut mid → RunsTo p k mid post) : RunsTo p (n+k) m post := by
  obtain ⟨mid, path, cond⟩ := first
  obtain ⟨last, rest, result⟩ := next mid cond
  exact ⟨last, path.trans rest, result⟩

/-- Follow the given absolute PCs using a matching code block and a version
equation. Supply the relevant register, read and branch facts. Each step
checks the decoded instruction, its actual successor PC, and the VM effect. -/
syntax "sbpf_path " term:arg term:arg " at " num+ " using " "[" term,* "]" : tactic
macro_rules
  | `(tactic| sbpf_path $code $version at $pcs:num* using [$facts,*]) => do
    let steps ← pcs.mapM fun pc => `(tactic|
      refine RunsTo.next_at (pc := $pc) (by simp +ground [sbpf, $[$facts:term],*])
        (CodeBlock.Matches.fetch $code $version (by decide) (by rfl) (by rfl))
        (by first
            | rw [exec_load_read]; simp +ground [sbpf, MemSz.bytes, $[$facts:term],*] <;> rfl
            | refine (exec_store_translated _ _ _ _ _ _
                (by simp +ground [sbpf, MemSz.bytes, $[$facts:term],*] <;> rfl)).trans ?_
              simp +ground [sbpf, MemSz.bytes, $[$facts:term],*] <;> rfl
            | apply exec_lddw_at (pc := $pc)
              · simp +ground [sbpf, $[$facts:term],*]
              · exact CodeBlock.Matches.word $code (by decide) (by rfl)
            | simp +ground [sbpf, $[$facts:term],*] <;> rfl) ?_)
    `(tactic| ($[$steps:tactic]*))

end Svm
