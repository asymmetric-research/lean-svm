/-! ELF64 constants used by the sBPF loader (`src/ballet/elf/fd_elf.h`). -/
namespace Svm.Elf

/-- `0x7f, 'E', 'L', 'F'` read as one little-endian word. -/
def elfMagic : Nat := 0x464c457f
def elfClass64 : Nat := 2
def elfDataLsb : Nat := 1
def evCurrent : Nat := 1
def osabiNone : Nat := 0
def etDyn : Nat := 3
def emBpf : Nat := 247
def emSbpf : Nat := 263

def ptLoad : Nat := 1
def ptDynamic : Nat := 2
def pfRead : Nat := 4
def pfExec : Nat := 1

def shtNull : Nat := 0
def shtSymtab : Nat := 2
def shtStrtab : Nat := 3
def shtDynamic : Nat := 6
def shtNobits : Nat := 8
def shtDynsym : Nat := 11
def shfWrite : Nat := 1
def shfAlloc : Nat := 2
def sttFunc : Nat := 2

@[match_pattern] def dtNull : Nat := 0
@[match_pattern] def dtSymtab : Nat := 6
@[match_pattern] def dtRel : Nat := 17
@[match_pattern] def dtRelSz : Nat := 18
@[match_pattern] def dtRelEnt : Nat := 19

/-- `R_BPF_64_64`: absolute address in an `lddw` pair. -/
@[match_pattern] def rBpf64Abs : Nat := 1
@[match_pattern] def rBpf64Relative : Nat := 8
/-- `R_BPF_64_32`: function or syscall key in a call immediate. -/
@[match_pattern] def rBpf64Call : Nat := 10

end Svm.Elf
