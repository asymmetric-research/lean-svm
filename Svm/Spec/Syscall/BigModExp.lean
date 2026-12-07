import Svm.Spec.Syscall.Ctx
import Svm.Spec.Crypto.Fp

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

open Bincode.Codec in
def BigModExp.paramsCodec : Bincode.Codec (SliceDesc × SliceDesc × SliceDesc) :=
  SliceDesc.codec ⊗ SliceDesc.codec ⊗ SliceDesc.codec

def bigModExp : Syscall := fun paramsAddr resultAddr _ _ _ => do
  charge 50
  let paramsSize := 3 * SliceDesc.size
  let params ← readBytes (← ld paramsAddr 8 paramsSize) paramsSize
  let (baseDesc, expDesc, modDesc) := BigModExp.paramsCodec.readAt paramsSize params 0
  if baseDesc.len > 512 || expDesc.len > 512 || modDesc.len > 512 then fail .syscall
  let exp ← readDescBytes expDesc
  charge (BigModExp.operationCost exp baseDesc.len modDesc.len)
  let base ← readDescBytes baseDesc
  let modulus ← readDescBytes modDesc
  let m := loadLE modulus 0 modDesc.len
  if m ≤ 1 || m % 2 = 0 then fail .syscall
  let out ← st resultAddr 1 modDesc.len
  let result := Crypto.powMod (loadLE base 0 baseDesc.len) (loadLE exp 0 expDesc.len) m
  writeBytes out (Bytes.le modDesc.len result)
  setR0 0

end Svm.Sys
