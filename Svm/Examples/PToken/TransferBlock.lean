import Svm.Proof.Steps
import Svm.Proof.Sym
import Svm.Proof.Memory
import Svm.Examples.PToken.Accounting

/-!
The five actual instructions at .text PCs 5183..5187 of the pinned ELF.
The extraction script checks their bytes against the ELF's SHA-256.

TransferWriteback composes this block with the flat ABI account layout,
VM return and loader writeback. Entrypoint reachability and authorization
remain obligations of the whole-program proof.
No source-to-binary correspondence is assumed.
-/
namespace Svm.Examples.PToken

def transferWords : Array U64 :=
  #[0x231f, 0xa0317b, 0x29a81379, 0x230f, 0x29a8317b]

/-- The program contains this exact window at its actual PCs. -/
def HasTransferBlock (p : Program) : Prop :=
  p.version = .v0 ∧
  p.instrAt 5183 = some (.alu .w64 .sub 3 (.reg 2)) ∧
  p.instrAt 5184 = some (.store .q 1 0x00a0 (.reg 3)) ∧
  p.instrAt 5185 = some (.load .q 3 1 0x29a8) ∧
  p.instrAt 5186 = some (.alu .w64 .add 3 (.reg 2)) ∧
  p.instrAt 5187 = some (.store .q 1 0x29a8 (.reg 3))

theorem transferWords_decode :
    (transferWords.toList.map (fun w => decode .v0 (RawInstr.ofWord w))) =
    [some (.alu .w64 .sub 3 (.reg 2)), some (.store .q 1 0x00a0 (.reg 3)),
     some (.load .q 3 1 0x29a8), some (.alu .w64 .add 3 (.reg 2)),
     some (.store .q 1 0x29a8 (.reg 3))] := by decide

theorem hasTransferBlock_of_words (p : Program) (hv : p.version = .v0)
    (h0 : p.text[5183]? = some 0x231f)
    (h1 : p.text[5184]? = some 0xa0317b)
    (h2 : p.text[5185]? = some 0x29a81379)
    (h3 : p.text[5186]? = some 0x230f)
    (h4 : p.text[5187]? = some 0x29a8317b) : HasTransferBlock p := by
  refine ⟨hv, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Program.instrAt, h0, h1, h2, h3, h4, hv, Option.bind_some] <;> decide

section

variable (p : Program) (m : Machine) (source destination amount supply : U64)
    (rest : Nat) (srcLoc dstLoc : Loc)
    (hcode : HasTransferBlock p) (hvas : p.vasAdjust = false)
    (hpc : m.pc = 5183) (hsource : m.getReg 3 = source) (hamount : m.getReg 2 = amount)
    (hsrc : m.mem.translate p.memCfg (m.getReg 1 + 0xa0) 8 true = some srcLoc)
    (hdst : (m.mem.store srcLoc 8 (source-amount)).translate p.memCfg
      (m.getReg 1 + 0x29a8) 8 false = some dstLoc)
    (hdstw : (m.mem.store srcLoc 8 (source-amount)).translate p.memCfg
      (m.getReg 1 + 0x29a8) 8 true = some dstLoc)
    (hload : (m.mem.store srcLoc 8 (source-amount)).load dstLoc 8 = destination)
    (hinv : SupplyInvariant source destination supply rest) (henough : amount ≤ source)

include hcode hpc hsource hamount hsrc hdst hdstw hload hinv henough

/-- The two successful write translations suffice for either setting of
virtual-address-space adjustment. -/
theorem transfer_block_state :
    ∃ m', Machine.Steps p 5 m m' ∧ m'.pc = 5188 ∧
      m'.getReg 1 = m.getReg 1 ∧ m'.frames = m.frames ∧
      m'.mem = (m.mem.store srcLoc 8 (source-amount)).store dstLoc 8 (destination+amount) ∧
      (source-amount).toNat + (destination+amount).toNat = source.toNat + destination.toNat := by
  obtain ⟨_hv, hi0, hi1, hi2, hi3, hi4⟩ := hcode
  let m1 := (m.setReg 3 (source-amount)).advance
  let m2 := (m1.setMem (m.mem.store srcLoc 8 (source-amount))).advance
  let m3 := (m2.setReg 3 destination).advance
  let m4 := (m3.setReg 3 (destination+amount)).advance
  let m5 := (m4.setMem ((m.mem.store srcLoc 8 (source-amount)).store dstLoc 8 (destination+amount))).advance
  have he0 : exec p m (.alu .w64 .sub 3 (.reg 2)) = .next m1 := by
    simp [m1, exec, sbpf, hsource, hamount]
  have he1 : exec p m1 (.store .q 1 0x00a0 (.reg 3)) = .next m2 := by
    simp [m1, m2, exec, sbpf, MemSz.bytes, Memory.growForWrite_eq_of_translate hsrc]
    rw [hsrc]
  have he2 : exec p m2 (.load .q 3 1 0x29a8) = .next m3 := by
    simp [m1, m2, m3, exec, sbpf, MemSz.bytes]
    simp only [hdst]
    rw [hload]
  have he3 : exec p m3 (.alu .w64 .add 3 (.reg 2)) = .next m4 := by
    simp [m1, m2, m3, m4, exec, sbpf, hamount]
  have he4 : exec p m4 (.store .q 1 0x29a8 (.reg 3)) = .next m5 := by
    simp [m1, m2, m3, m4, m5, exec, sbpf, MemSz.bytes, Memory.growForWrite_eq_of_translate hdstw]
    rw [hdstw]
  refine ⟨m5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Machine.Steps.next (by simpa [hpc] using hi0) he0
      (Machine.Steps.next (by simpa [m1, sbpf, hpc] using hi1) he1
      (Machine.Steps.next (by simpa [m1, m2, sbpf, hpc] using hi2) he2
      (Machine.Steps.next (by simpa [m1, m2, m3, sbpf, hpc] using hi3) he3
      (Machine.Steps.next (by simpa [m1, m2, m3, m4, sbpf, hpc] using hi4) he4 (Machine.Steps.refl m5)))))
  · simp [m1, m2, m3, m4, m5, sbpf, hpc]
  · simp [m1, m2, m3, m4, m5, sbpf]
  · simp [m1, m2, m3, m4, m5, sbpf]
  · simp [m1, m2, m3, m4, m5, sbpf]
  · obtain ⟨hs, hd, _⟩ := transfer_conserves source destination supply amount rest hinv henough
    omega

theorem transfer_block_of_translations :
    ∃ m', Machine.Steps p 5 m m' ∧ m'.pc = 5188 ∧
      m'.mem = (m.mem.store srcLoc 8 (source-amount)).store dstLoc 8 (destination+amount) ∧
      (source-amount).toNat + (destination+amount).toNat = source.toNat + destination.toNat := by
  obtain ⟨m', steps, pc, _, _, mem, funds⟩ := transfer_block_state p m source destination amount
    supply rest srcLoc dstLoc hcode hpc hsource hamount hsrc hdst hdstw hload hinv henough
  exact ⟨m', steps, pc, mem, funds⟩

include hvas in
set_option linter.unusedSectionVars false in
/-- The original formulation for executions with virtual-address adjustment disabled. -/
theorem transfer_block :
    ∃ m', Machine.Steps p 5 m m' ∧ m'.pc = 5188 ∧
      m'.mem = (m.mem.store srcLoc 8 (source-amount)).store dstLoc 8 (destination+amount) ∧
      (source-amount).toNat + (destination+amount).toNat = source.toNat + destination.toNat :=
  transfer_block_of_translations p m source destination amount supply rest srcLoc dstLoc
    hcode hpc hsource hamount hsrc hdst hdstw hload hinv henough

end
end Svm.Examples.PToken
