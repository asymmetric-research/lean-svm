import Svm.Exec.Specialize
import Svm.Exec.Elf
import Svm.Spec.Runtime.ProgramLoad

/-! Specialize the ELF read path in dependency order, so `readyProgram`
uses the word-load refinements. Index call destinations when constructing
the program, so checking a call target needs only an array read. -/

namespace Svm.Exec.Loader

compile_for_exec Elf.Ehdr.read as ehdr
compile_for_exec Elf.Phdr.read as phdr
compile_for_exec Elf.Shdr.read as shdr
compile_for_exec Elf.Sym.read as sym
compile_for_exec Elf.nthShdr as nthShdr
compile_for_exec Elf.nthPhdr as nthPhdr
compile_for_exec Elf.readVersion as version
compile_for_exec Elf.peekStrict as peekStrict
compile_for_exec Elf.loadStrict as strict
compile_for_exec Elf.Lenient.readHeader as readHeader
compile_for_exec Elf.Lenient.checkHeaderTables as checkHeaderTables
compile_for_exec Elf.Lenient.parseProgramHeaders as parseProgramHeaders
compile_for_exec Elf.Lenient.parseSectionHeaders as parseSectionHeaders
compile_for_exec Elf.Lenient.indexNamedSections as indexNamedSections
compile_for_exec Elf.Lenient.dynamicTableRange as dynamicTableRange
compile_for_exec Elf.Lenient.readDynamicTags as readDynamicTags
compile_for_exec Elf.Lenient.relocationOffset as relocationOffset
compile_for_exec Elf.Lenient.parseRelocationTable as parseRelocationTable
compile_for_exec Elf.Lenient.parseDynamicSymtab as parseDynamicSymtab
compile_for_exec Elf.lenientParse as parse
compile_for_exec Elf.lenientValidate as validate
compile_for_exec Elf.relSymbol as symbol
compile_for_exec Elf.relocAbs as relocAbs
compile_for_exec Elf.relocRelative as relocRelative
compile_for_exec Elf.relocCall as relocCall
compile_for_exec Elf.fixupRelativeCalls as fixupRelativeCalls
compile_for_exec Elf.relocate as relocate
compile_for_exec Elf.roLayout as roLayout
compile_for_exec Elf.loadLenient as lenient
compile_for_exec Elf.load as load

/-- Mark every in-range target. The table's length is the text length,
so out-of-range entries cannot make any PC callable. -/
private def markTargets (targets : List Nat) (table : Array Bool) : Array Bool :=
  targets.foldl (fun t pc => t.setIfInBounds pc true) table

private theorem markTargets_getD (targets : List Nat) (table : Array Bool) (pc : Nat) :
    (markTargets targets table).getD pc false =
      (table.getD pc false || (pc < table.size && targets.contains pc)) := by
  induction targets generalizing table with
  | nil => simp [markTargets]
  | cons target rest ih =>
    change (markTargets rest (table.setIfInBounds target true)).getD pc false = _
    rw [ih]
    simp only [Array.size_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
      List.contains_cons]
    by_cases h : target = pc
    · subst target
      by_cases bound : pc < table.size <;> simp [bound]
    · simp [h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

private def indexedProgram (l : Elf.Loaded) (f : FeatureSet) (deploy : Bool) : Refinement (l.toProgram f deploy) :=
  let table := markTargets l.calldests (Array.replicate l.textCnt false)
  have lookup : (fun pc => table.getD pc false) = (fun pc => pc < l.textCnt && l.calldests.contains pc) := by
    funext pc
    rw [markTargets_getD]
    by_cases h : pc < l.textCnt <;> simp [Array.getD_eq_getD_getElem?, h]
  ⟨_, by unfold Elf.Loaded.toProgram; rw [← lookup]⟩

def toProgram (l : Elf.Loaded) (f : FeatureSet) (deploy : Bool) : Program :=
  (indexedProgram l f deploy).val

@[csimp] theorem toProgram_eq : @Elf.Loaded.toProgram = @toProgram := by
  funext l f deploy
  exact (indexedProgram l f deploy).property.symm

compile_for_exec Elf.Loaded.valid as valid
compile_for_exec Svm.loadProgram as loadProgram
compile_for_exec Svm.readyProgram as readyProgram

end Svm.Exec.Loader
