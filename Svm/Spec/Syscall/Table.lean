import Svm.Spec.Syscall.Util
import Svm.Spec.Syscall.Hash
import Svm.Spec.Syscall.Secp256k1
import Svm.Spec.Syscall.Curve
import Svm.Spec.Syscall.AltBn128
import Svm.Spec.Syscall.Poseidon
import Svm.Spec.Syscall.BigModExp
import Svm.Spec.Syscall.Runtime
import Svm.Spec.Syscall.Pda
import Svm.Spec.Syscall.Cpi

/-!
# Syscall table

Models: Firedancer `fd_vm_syscall_register_all`
(`src/flamenco/vm/syscall/fd_vm_syscall.c`).

Names registered by Firedancer but not yet modelled are listed in
`Sys.unmodelled` so that the gap is explicit and tests can tell
"unmodelled" from "unknown".
-/

namespace Svm.Sys

/-- The modelled syscalls by name.  `invoke` executes an instruction on
behalf of the cross-program invocation syscalls. -/
def table (invoke : Invoker) : List (String × Syscall) :=
  [ ("abort", abort),
    ("sol_panic_", panic),
    ("sol_alloc_free_", allocFree),
    ("sol_log_", log),
    ("sol_log_64_", log64),
    ("sol_log_compute_units_", logComputeUnits),
    ("sol_log_pubkey", logPubkey),
    ("sol_log_data", logData),
    ("sol_memcpy_", memcpy),
    ("sol_memmove_", memmove),
    ("sol_memcmp_", memcmp),
    ("sol_memset_", memset),
    ("sol_sha256", sha256),
    ("sol_keccak256", keccak256),
    ("sol_sha512", sha512),
    ("sol_secp256k1_recover", secp256k1Recover),
    ("sol_curve_validate_point", curveValidatePoint),
    ("sol_curve_group_op", curveGroupOp),
    ("sol_curve_multiscalar_mul", curveMultiscalarMul),
    ("sol_curve_decompress", curveDecompress),
    ("sol_curve_pairing_map", curvePairingMap),
    ("sol_alt_bn128_group_op", altBn128GroupOp),
    ("sol_alt_bn128_compression", altBn128Compression),
    ("sol_poseidon", poseidon),
    ("sol_big_mod_exp", bigModExp),
    ("sol_create_program_address", createProgramAddress),
    ("sol_try_find_program_address", tryFindProgramAddress),
    ("sol_get_clock_sysvar", getClock),
    ("sol_get_epoch_schedule_sysvar", getEpochSchedule),
    ("sol_get_rent_sysvar", getRent),
    ("sol_get_last_restart_slot", getLastRestartSlot),
    ("sol_get_sysvar", getSysvar),
    ("sol_get_epoch_rewards_sysvar", getEpochRewards),
    ("sol_get_epoch_stake", getEpochStake),
    ("sol_get_stack_height", getStackHeight),
    ("sol_get_return_data", getReturnData),
    ("sol_set_return_data", setReturnData),
    ("sol_get_processed_sibling_instruction", getProcessedSiblingInstruction),
    ("sol_invoke_signed_c", invokeSigned .c invoke),
    ("sol_invoke_signed_rust", invokeSigned .rust invoke) ]

def unmodelled : List String :=
  []

def byName? (invoke : Invoker) (name : String) : Option Syscall :=
  ((table invoke).find? (·.1 == name)).map (·.2)

/-- Run a syscall on the argument registers of the current VM state. -/
def invoke (sc : Syscall) (s : SysState) : Except (Halt SyscallErr) Unit × SysState :=
  let r (i : Reg) : Nat := (s.vm.getReg i).toNat
  (sc (r 1) (r 2) (r 3) (r 4) (r 5)).run.run s

end Svm.Sys
