#!/usr/bin/env bash
# Generate the Firedancer-only oracle fixtures the public test vectors lack
# and run the model against them.
#
# usage: gen_oracles.sh <firedancer checkout> <test-vectors checkout> [out dir]
#
# Needs libfd_exec_sol_compat.so:
#   make -j CC=clang "$(make --silent CC=clang objdir)/lib/libfd_exec_sol_compat.so"
#
# Sets produced (see tools/fd_oracle/{rebaseline,gen_cpi}.py):
#   cpi-vas, cpi-vas-dm        public CPI syscall fixtures, gates forced on
#   vmprog-vas, vmprog-vas-dm  public vm-programs instruction fixtures, likewise
#   gencpi-{legacy,vas,vasdm}  generated well-formed invocations of the system
#                              program, one set per memory mapping mode
#   genprog-{legacy,vas,vasdm} generated sBPF programs that write accounts and
#                              invoke each other
#   genloader                  upgradeable-loader management instructions
set -euo pipefail
FD="$(cd "${1:?usage: gen_oracles.sh <firedancer> <test-vectors> [out]}" && pwd)"
TV="$(cd "${2:?}" && pwd)"
OUT="${3:-$HOME/.cache/svm-lean/generated}"
here="$(cd "$(dirname "$0")/.." && pwd)"
VAS=virtual_address_space_adjustments
DM=account_data_direct_mapping
reb="python3 $here/tools/fd_oracle/rebaseline.py $FD"
gen="python3 $here/tools/fd_oracle/gen_cpi.py $FD $(ls "$TV"/syscall/fixtures/cpi/*.fix | head -1)"
$reb syscall "$TV/syscall/fixtures/cpi" "$OUT/cpi-vas" $VAS
$reb syscall "$TV/syscall/fixtures/cpi" "$OUT/cpi-vas-dm" $VAS $DM
$reb instr "$TV/instr/fixtures/vm-programs" "$OUT/vmprog-vas" $VAS
$reb instr "$TV/instr/fixtures/vm-programs" "$OUT/vmprog-vas-dm" $VAS $DM
prog="python3 $here/tools/fd_oracle/gen_prog.py $FD $(ls "$TV"/instr/fixtures/vm-programs/*.fix | head -1)"
$prog "$OUT/genprog-legacy" 4000 1
$prog "$OUT/genprog-vas" 4000 2 $VAS
$prog "$OUT/genprog-vasdm" 4000 3 $VAS $DM
# A template with rent and clock sysvars; gates marked ~ are on in half of
# the fixtures.
python3 "$here/tools/fd_oracle/gen_loader.py" "$FD" \
  "$TV/instr/fixtures/bpf-loader-v3/0014328e5a21619f3c4d4fd69c9029d2df9a34ab_505405.fix" \
  "$OUT/genloader" 6000 1 loader_v3_minimum_extend_program_size \
  ~loader_v3_set_program_data_to_elf_length ~loader_v3_allow_prefunded_programdata \
  ~disable_sbpf_v0_v1_v2_deployment ~loader_v3_remove_extend_program \
  ~unbound_loader_v3_instruction_data ~create_account_allow_prefund
$gen "$OUT/gencpi-legacy" 3000 1
$gen "$OUT/gencpi-vas" 3000 2 $VAS
$gen "$OUT/gencpi-vasdm" 3000 3 $VAS $DM
t="$here/.lake/build/bin/svm-test"
for d in cpi-vas cpi-vas-dm gencpi-legacy gencpi-vas gencpi-vasdm; do "$t" syscall "$OUT/$d" 2>&1 | tail -1; done
for d in vmprog-vas vmprog-vas-dm genprog-legacy genprog-vas genprog-vasdm genloader; do "$t" instrfx "$OUT/$d" 2>&1 | tail -1; done
