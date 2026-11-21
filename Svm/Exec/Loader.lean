import Svm.Exec.Specialize
import Svm.Exec.Elf
import Svm.Spec.Runtime.ProgramLoad

/-! Specialize the ELF read path in dependency order, so `readyProgram`
does not call a reader compiled before the word-load refinements. -/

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
def toProgram (l : Elf.Loaded) (f : FeatureSet) (deploy : Bool) : Program :=
  (show Refinement (l.toProgram f deploy) from ⟨_, by unfold Elf.Loaded.toProgram; rfl⟩).val

@[csimp] theorem toProgram_eq : @Elf.Loaded.toProgram = @toProgram := rfl
compile_for_exec Elf.Loaded.valid as valid
compile_for_exec Svm.loadProgram as loadProgram
compile_for_exec Svm.readyProgram as readyProgram

end Svm.Exec.Loader
