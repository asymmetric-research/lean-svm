import Svm.Spec.Syscall.Ctx
import Svm.Exec.Memory

namespace Svm.Sys

/-- `writeBytes` as compiled (`writeBytes_eq_writeBytesFast`).  `writeBytes`
reads the memory as the state still holds it, so the region has two
owners and `copySlice` copies all of it first; here the memory is updated
inside the state, and the region is written in place. -/
def writeBytesFast (l : Loc) (b : ByteArray) : SysM Unit :=
  modify fun s => { s with vm := { s.vm with toMachine :=
    { s.vm.toMachine with mem := s.vm.mem.copyInto l.region l.off b } } }

@[csimp] theorem writeBytes_eq_writeBytesFast : @writeBytes = @writeBytesFast := by
  funext l b
  simp only [writeBytes, writeBytesFast, getMem, setMem, Memory.copyInto_eq, Machine.setMem]
  rfl

end Svm.Sys
