import Svm.Spec.Syscall.Ctx
import Svm.Spec.Crypto.Sha256
import Svm.Spec.Crypto.Ed25519

/-!
# Program derived addresses

Models: Firedancer `src/flamenco/vm/syscall/fd_vm_syscall_pda.c`.
Agave: `syscalls/src/lib.rs` (`SyscallCreateProgramAddress`,
`SyscallTryFindProgramAddress`), `solana-pubkey` (`create_program_address`).

A PDA is the SHA-256 of the seeds, an optional bump byte, the program id and
the marker "ProgramDerivedAddress", provided that hash is *not* a point on
the Ed25519 curve (so no private key exists for it).
-/

namespace Svm

/-- `FD_VM_PDA_SEEDS_MAX`. -/
def pdaSeedsMax : Nat := 16
/-- `FD_VM_PDA_SEED_MEM_MAX`. -/
def pdaSeedMemMax : Nat := 32

def pdaMarker : ByteArray := "ProgramDerivedAddress".toUTF8

/-- Firedancer `fd_vm_derive_pda` without its error reporting: `none` when
the address is not a valid PDA (too many seeds with the bump, or on the
curve).  Seed lengths are checked by the callers. -/
def derivePda (programId : ByteArray) (seeds : Array ByteArray) (bump : Option UInt8) :
    Option ByteArray :=
  if seeds.size + (if bump.isSome then 1 else 0) > pdaSeedsMax then none
  else
    let msg := seeds.foldl (· ++ ·) ByteArray.empty
      ++ (match bump with | some b => ByteArray.mk #[b] | none => ByteArray.empty)
      ++ programId ++ pdaMarker
    let h := Crypto.Sha256.hash msg
    if Crypto.Ed25519.isOnCurve h then none else some h

namespace Sys

/-- `FD_VM_CREATE_PROGRAM_ADDRESS_UNITS`. -/
def createProgramAddressUnits : Nat := 1500

/-- Firedancer `fd_vm_translate_and_check_program_address_inputs`, syscall
flavour: the seed slice, each seed, then the program id. -/
def translatePdaInputs (seedsVaddr seedsCnt programIdVaddr : Nat) :
    SysM (Array ByteArray × ByteArray) := do
  let l ← sliceLd seedsVaddr 8 (satMul seedsCnt 16)
  if seedsCnt > pdaSeedsMax then throw .syscall
  let vecs ← readSlice l (seedsCnt * 16)
  let mut seeds : Array ByteArray := #[]
  for i in [0:seedsCnt] do
    let sz := u64At vecs (16 * i + 8)
    if sz > pdaSeedMemMax then throw .syscall
    let sl ← sliceLd (u64At vecs (16 * i)) 1 sz
    seeds := seeds.push (← readSlice sl sz)
  let pl ← ld programIdVaddr 1 32
  return (seeds, ← readBytes pl 32)

/-- `sol_create_program_address`: r0 = 1 if the seeds give no valid PDA. -/
def createProgramAddress : Syscall := fun seedsVaddr seedsCnt pidVaddr out _ => do
  charge createProgramAddressUnits
  let (seeds, pid) ← translatePdaInputs seedsVaddr seedsCnt pidVaddr
  match derivePda pid seeds none with
  | none => setR0 1
  | some addr =>
    let [a] ← translateMut [{ vaddr := out, align := 1, sz := 32, isSlice := true }]
      | throw .syscall
    writeSlice a addr
    setR0 0

/-- `sol_try_find_program_address`: tries bumps 255 down to 1, charging
again for every miss. -/
def tryFindProgramAddress : Syscall := fun seedsVaddr seedsCnt pidVaddr out bumpVaddr => do
  charge createProgramAddressUnits
  let (seeds, pid) ← translatePdaInputs seedsVaddr seedsCnt pidVaddr
  for i in [0:255] do
    let bump := UInt8.ofNat (255 - i)
    match derivePda pid seeds (some bump) with
    | some addr =>
      let [some b, a] ← translateMut
          [{ vaddr := bumpVaddr, align := 1, sz := 1, isSlice := false },
           { vaddr := out, align := 1, sz := 32, isSlice := true }]
        | throw .syscall
      writeSlice a addr
      writeBytes b (ByteArray.mk #[bump])
      setR0 0
      return
    | none => charge createProgramAddressUnits
  setR0 1

end Sys
end Svm
