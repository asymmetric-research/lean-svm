import Svm.Spec.Sbpf.Vm

/-! Bind a contiguous range of sBPF instruction words to a loaded program.
Only the range used by a proof needs to be specified. -/
namespace Svm

structure CodeBlock where
  start : Nat
  words : Array U64
  deriving DecidableEq

namespace CodeBlock

def Matches (block : CodeBlock) (p : Program) : Prop :=
  p.text.extract block.start (block.start + block.words.size) = block.words

instance (block : CodeBlock) (p : Program) : Decidable (block.Matches p) :=
  inferInstanceAs (Decidable (_ = block.words))

theorem Matches.word {block : CodeBlock} {p : Program} (h : block.Matches p)
    {pc : Nat} {raw : U64} (lo : block.start ≤ pc) (atPc : block.words[pc - block.start]? = some raw) :
    p.text[pc]? = some raw := by
  rw [← h] at atPc
  rw [Array.getElem?_extract] at atPc
  split at atPc
  · simpa only [Nat.add_sub_of_le lo] using atPc
  · contradiction

/-- Fetch and decode at an absolute PC in this block. -/
theorem Matches.fetch {block : CodeBlock} {p : Program} (h : block.Matches p)
    {v : SbpfVersion} (version : p.version = v) {pc : Nat} {raw : U64} {i : Instr}
    (lo : block.start ≤ pc) (word : block.words[pc - block.start]? = some raw)
    (decoded : decode v (RawInstr.ofWord raw) = some i) : p.instrAt pc = some i := by
  simp only [Program.instrAt, h.word lo word, Option.bind_some, version, decoded]

end CodeBlock
end Svm
