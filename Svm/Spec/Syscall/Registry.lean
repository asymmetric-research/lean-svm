import Svm.Spec.Features
import Svm.Spec.Sbpf.Murmur3

/-!
# Which syscalls a program may call

Models: Firedancer `fd_vm_syscall_register_slot`
(`src/flamenco/vm/syscall/fd_vm_syscall.c`).
Agave: `syscalls/src/lib.rs` (`create_program_runtime_environment_v1`).

The set depends on the active features and on whether the program is being
deployed (deployment forbids `sol_alloc_free_`).  Programs refer to a
syscall by the Murmur3 hash of its name.
-/

namespace Svm

def registeredSyscalls (f : FeatureSet) (isDeploy : Bool) : List String :=
  ["abort", "sol_panic_"]
  ++ (if isDeploy then [] else ["sol_alloc_free_"])
  ++ ["sol_log_", "sol_log_64_", "sol_log_compute_units_", "sol_log_pubkey",
      "sol_create_program_address", "sol_try_find_program_address", "sol_sha256",
      "sol_keccak256", "sol_secp256k1_recover"]
  ++ (if f.active .enable_sha512_syscall then ["sol_sha512"] else [])
  ++ ["sol_get_clock_sysvar", "sol_get_epoch_schedule_sysvar", "sol_get_rent_sysvar",
      "sol_get_last_restart_slot"]
  ++ (if f.active .get_sysvar_syscall_enabled then ["sol_get_sysvar"] else [])
  ++ (if f.active .enable_get_epoch_stake_syscall then ["sol_get_epoch_stake"] else [])
  ++ ["sol_memcpy_", "sol_memmove_", "sol_memcmp_", "sol_memset_", "sol_invoke_signed_c",
      "sol_invoke_signed_rust", "sol_set_return_data", "sol_get_return_data", "sol_log_data",
      "sol_get_processed_sibling_instruction", "sol_get_stack_height",
      "sol_get_epoch_rewards_sysvar", "sol_curve_validate_point", "sol_curve_group_op",
      "sol_curve_multiscalar_mul", "sol_curve_decompress", "sol_curve_pairing_map",
      "sol_alt_bn128_group_op", "sol_alt_bn128_compression"]
  ++ (if f.active .enable_big_mod_exp_syscall then ["sol_big_mod_exp"] else [])
  ++ ["sol_poseidon"]

/-- The syscall a key names, if registered. -/
def syscallByKey (f : FeatureSet) (isDeploy : Bool) (key : UInt32) : Option String :=
  (registeredSyscalls f isDeploy).find? (symbolKey · == key)

end Svm
