import Svm.Spec.Syscall.Curve
import Svm.Spec.Syscall.AltBn128

namespace Svm.Test.CurveSyscalls

def run : IO Unit := do
  -- The generator has order n, so [2n+1]G = G even though 2n+1 needs 257 bits.
  let c := Crypto.secp256r1
  let generator := some (c.gx, c.gy)
  unless c.mul (2 * c.n + 1) generator == generator do
    throw (IO.userError "P256 scalar multiplication truncated a high bit")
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
  for be in [true, false] do
    let coord := fun n => Sys.Bn.ofNat n be
    let xy := coord 1 ++ coord 2
    let minusY := Sys.Bn.withFlag (coord 1) be Sys.Bn.flagNeg
    unless Sys.Bn.g1Compress xy be == some (coord 1) &&
        Sys.Bn.g1Decompress minusY be == some (coord 1 ++ coord (Crypto.Bn254.p - 2)) do
      throw (IO.userError "BN254 compressed sign or byte order")
    -- Check the coefficient before accepting the infinity flag in either group.
    let bad := Sys.Bn.withFlag (coord Crypto.Bn254.p) be Sys.Bn.flagInf
    let badTwist := if be then bad ++ coord 0 else coord 0 ++ bad
    unless (Sys.Bn.g1Decompress bad be).isNone && (Sys.Bn.g2Decompress badTwist be).isNone do
      throw (IO.userError "BN254 accepted an out-of-range flagged coordinate")
  -- BLS12-381 G1 addition and subtraction skip the subgroup check, but still
  -- reject (0, 2): it is on the curve, and `blst` refuses to decode x = 0.
  let g := Crypto.Bls12381.be48 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
    ++ Crypto.Bls12381.be48 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
  let onHeap (left : ByteArray) : SysState :=
    let blsHeap := left ++ g ++ ByteArray.mk (Array.replicate 96 0xee)
    { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem ⟨.empty, .empty, blsHeap, #[], 0⟩ } }
  for op in [0, 1] do
    let (.ok (), sum) := (Sys.curveGroupOp 0x85 op addr (addr + 96) (addr + 192)).run.run (onHeap g)
      | throw (IO.userError "G1 addition of the generator failed")
    unless sum.vm.getReg 0 == 0 do throw (IO.userError "G1 addition rejected the generator")
    let x0 := onHeap (Crypto.Bls12381.be48 0 ++ Crypto.Bls12381.be48 2)
    let (.ok (), out) := (Sys.curveGroupOp 0x85 op addr (addr + 96) (addr + 192)).run.run x0
      | throw (IO.userError "G1 addition with x = 0 failed hard")
    unless out.vm.getReg 0 == 1 && out.vm.mem.heap == x0.vm.mem.heap do
      throw (IO.userError "G1 addition accepted an operand with x = 0")

end Svm.Test.CurveSyscalls
