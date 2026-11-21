import Svm.Spec.Syscall.Ctx
import Svm.Spec.Crypto.Sha256
import Svm.Spec.Crypto.Keccak256
import Svm.Spec.Crypto.Sha512

/-!
# Hash syscalls

Models: Firedancer `src/flamenco/vm/syscall/fd_vm_syscall_hash.c`.
Agave: `syscalls/src/lib.rs` (`SyscallHash`).

All hash syscalls share one shape: a slice of byte slices is hashed in
order into a 32-byte result.
-/

namespace Svm.Sys

/-- `FD_VM_SHA256_MAX_SLICES`. -/
def hashMaxSlices : Nat := 20000
/-- `FD_VM_SHA256_BASE_COST`. -/
def hashBaseCost : Nat := 85
/-- `FD_VM_SHA256_BYTE_COST`. -/
def hashByteCost : Nat := 1

def hashSyscall (hash : ByteArray → ByteArray) (outLen : Nat) : Syscall :=
  fun valsAddr valsLen resultAddr _ _ => do
    if valsLen > hashMaxSlices then fail .syscall
    charge hashBaseCost
    let [out] ← translateMut [{ vaddr := resultAddr, align := 1, sz := outLen, isSlice := true }]
      | fail .syscall
    let mut msg := ByteArray.empty
    if valsLen > 0 then
      let vl ← ld valsAddr 8 (valsLen * 16)
      let vecs ← readBytes vl (valsLen * 16)
      for i in [0:valsLen] do
        let len := u64At vecs (16 * i + 8)
        let l ← sliceLd (u64At vecs (16 * i)) 1 len
        charge (max memOpBaseCost (satMul hashByteCost (len / 2)))
        msg := msg ++ (← readSlice l len)
    writeSlice out (hash msg)
    setR0 0

/-- `sol_sha256`. -/
def sha256 : Syscall := hashSyscall Crypto.Sha256.hash 32

/-- `sol_keccak256`. -/
def keccak256 : Syscall := hashSyscall Crypto.Keccak256.hash 32

/-- `sol_sha512`. -/
-- SIMD-0512 hashes the concatenated input slices and writes a 64-byte digest.
def sha512 : Syscall := hashSyscall Crypto.Sha512.hash 64

end Svm.Sys
