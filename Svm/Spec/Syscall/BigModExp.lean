import Svm.Spec.Syscall.Ctx
import Svm.Spec.Crypto.Ed25519

/-!
# `sol_big_mod_exp` (SIMD-0529)

Models: Firedancer `fd_vm_syscall_sol_big_mod_exp` and its cost helpers
(`src/flamenco/vm/syscall/fd_vm_syscall_big_mod_exp.c`), `fd_big_mod_exp`
(`src/ballet/bigint/fd_big_mod_exp.c`).
Agave: `syscalls/src/lib.rs` (`SyscallBigModExp`).

Operands are little endian, at most 512 bytes each. The modulus must be
odd and greater than one. Output has the modulus's encoded length and may
alias an input. The feature gate is applied by `Syscall.Registry`.
-/

namespace Svm.Sys

namespace BigModExp

/-- `fd_big_mod_exp_adjusted_exponent_length`: for encodings longer than
32 bytes, even zero high bytes contribute the length-based minimum. -/
def adjustedExponentLength (exp : ByteArray) : Nat :=
  let lo := exp.size - 32
  8 * lo + (loadLE exp lo (exp.size - lo)).log2

/-- `fd_big_mod_exp_operation_cost`, excluding the initial 50 CU.
An exponent equal to one takes the cheaper modular-reduction path. -/
def operationCost (exp : ByteArray) (baseLen modLen : Nat) : Nat :=
  let words := (max baseLen modLen + 7) / 8
  let complexity := words * words + 22
  if loadLE exp 0 exp.size = 1 then (complexity + 14) / 15
  else
    let expWords := adjustedExponentLength exp / 64 + 1
    (complexity * (12 + 80 * expWords) + 3) / 4

end BigModExp

def bigModExp : Syscall := fun paramsAddr resultAddr _ _ _ => do
  charge 50
  let params ← readBytes (← ld paramsAddr 8 48) 48
  let baseLen := u64At params 8
  let expLen := u64At params 24
  let modLen := u64At params 40
  if baseLen > 512 || expLen > 512 || modLen > 512 then throw .syscall
  let exp ← readSlice (← sliceLd (u64At params 16) 1 expLen) expLen
  charge (BigModExp.operationCost exp baseLen modLen)
  let base ← readSlice (← sliceLd (u64At params 0) 1 baseLen) baseLen
  let modulus ← readSlice (← sliceLd (u64At params 32) 1 modLen) modLen
  let m := loadLE modulus 0 modLen
  if m ≤ 1 || m % 2 = 0 then throw .syscall
  let out ← st resultAddr 1 modLen
  let result := Crypto.powMod (loadLE base 0 baseLen) (loadLE exp 0 expLen) m
  writeBytes out (ByteArray.mk ((Array.range modLen).map fun i =>
    UInt8.ofNat (result / 256 ^ i % 256)))
  setR0 0

end Svm.Sys
