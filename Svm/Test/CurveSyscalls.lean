import Svm.Spec.Syscall.Curve

namespace Svm.Test.CurveSyscalls

def run : IO Unit := do
  let heap := ByteArray.mk (Array.replicate 64 255)
  let s : SysState := {
    vm := {reg := Vector.replicate 16 7, pc := 0, frames := [], cu := 10000, mem := ⟨.empty, .empty, heap, #[], 0⟩}
    ctx := {features := .ofList [], txn := {keys := #[], accounts := #[]}, instr := ⟨0, #[], .empty⟩
            isDeprecated := false, epochStakes := .unavailable}
    memCfg := ⟨false, false, false⟩ }
  -- Unknown selectors and disabled P256 abort before charging or touching null inputs.
  for (id, op) in [(128, 0), (261, 0), (4, 0), (135, 0), (5, 3)] do
    let (.error (.failed .syscall), last) := (Sys.curveGroupOp id op 0 0 0).run.run s
      | throw (IO.userError s!"accepted curve/op {id}/{op}, or translated an input first")
    unless last.vm.cu == s.vm.cu do throw (IO.userError "charged an unsupported operation")
  let addr := 0x300000000
  -- An invalid Ristretto scalar soft-fails even with an unmapped result pointer.
  let (.ok (), bad) := (Sys.curveGroupOp 1 2 addr addr 0).run.run s
    | throw (IO.userError "translated the result of a failed multiplication")
  unless bad.vm.getReg 0 == 1 && bad.vm.cu == 7792 && bad.vm.mem.heap == heap do
    throw (IO.userError "incorrect soft-failure status, cost or output")
  -- Empty Edwards MSM ignores both null input pointers and writes its own identity.
  let (.ok (), empty) := (Sys.curveMultiscalarMul 0 0 0 0 addr).run.run s
    | throw (IO.userError "empty MSM required an input mapping")
  unless empty.vm.getReg 0 == 0 && empty.vm.cu == 7727 &&
      empty.vm.mem.heap == Bytes.le 32 1 ++ heap.extract 32 64 do
    throw (IO.userError "incorrect empty MSM identity, cost or output width")

end Svm.Test.CurveSyscalls
