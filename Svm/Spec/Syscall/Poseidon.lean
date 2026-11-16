import Svm.Spec.Syscall.AltBn128
import Svm.Spec.Crypto.Poseidon

/-!
# `sol_poseidon`

Models: Firedancer `fd_vm_syscall_sol_poseidon`
(`src/flamenco/vm/syscall/fd_vm_syscall_crypto.c`).
Agave: `syscalls/src/lib.rs` (`SyscallPoseidon`).

Hashes up to 12 values of 32 bytes, each a canonical element of the BN254
scalar field, in big or little endian.  Bad values are reported in `r0`
(1); bad parameters are errors.
-/

namespace Svm.Sys

/-- `FD_VM_SYSCALL_SOL_POSEIDON_MAX_VALS`. -/
def poseidonMaxVals : Nat := 12

def poseidon : Syscall := fun params endianness valsAddr valsLen resultAddr => do
  if params ≠ 0 then throw .syscall
  if endianness > 1 then throw .syscall
  if valsLen > poseidonMaxVals then throw .syscall
  charge (satAdd (satMul (satMul valsLen valsLen) 61) 542)
  let [out] ← translateMut [{ vaddr := resultAddr, align := 1, sz := 32, isSlice := true }]
    | throw .syscall
  if valsLen = 0 then setR0 1
  else
    let vecs ← readBytes (← ld valsAddr 8 (valsLen * 16)) (valsLen * 16)
    let mut vals : Array ByteArray := #[]
    for i in [0:valsLen] do
      let len := u64At vecs (16 * i + 8)
      vals := vals.push (← readSlice (← sliceLd (u64At vecs (16 * i)) 1 len) len)
    let be := endianness = 0
    let elems := vals.filterMap fun v =>
      if v.size = 32 && Bn.toNat v be < Crypto.Poseidon.q then some (Bn.toNat v be) else none
    match if elems.size = vals.size then Crypto.Poseidon.hash elems else none with
    | some h =>
      writeSlice out (Bn.ofNat h be)
      setR0 0
    | none => setR0 1

end Svm.Sys
