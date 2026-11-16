import Svm.Spec.Syscall.Ctx
import Svm.Spec.Crypto.Ecdsa

/-!
# `sol_secp256k1_recover`

Models: Firedancer `fd_vm_syscall_sol_secp256k1_recover`
(`src/flamenco/vm/syscall/fd_vm_syscall_crypto.c`).
Agave: `syscalls/src/lib.rs` (`SyscallSecp256k1Recover`).

Recovers the public key that produced an ECDSA signature over a 32-byte
hash, as Ethereum's `ecrecover` does.  Failures are reported in `r0`, not
as errors: 2 for a recovery id of 4 or more, 3 for a signature that does
not recover.
-/

namespace Svm.Sys

/-- `FD_VM_SECP256K1_RECOVER_COST`. -/
def secp256k1RecoverCost : Nat := 25000

def secp256k1Recover : Syscall := fun hashAddr recoveryId sigAddr resultAddr _ => do
  charge secp256k1RecoverCost
  let [out] ← translateMut [{ vaddr := resultAddr, align := 1, sz := 64, isSlice := true }]
    | throw .syscall
  let hash ← readBytes (← ld hashAddr 1 32) 32
  let sig ← readBytes (← ld sigAddr 1 64) 64
  if recoveryId ≥ 4 then setR0 2
  else match Crypto.secp256k1Recover hash sig recoveryId with
    | some key =>
      writeSlice out key
      setR0 0
    | none => setR0 3

end Svm.Sys
