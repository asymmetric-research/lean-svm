#!/usr/bin/env bash
# Generate the Firedancer-only oracle fixtures the public test vectors lack
# and run the model against them.
#
# usage: gen_oracles.sh <firedancer checkout> <test-vectors checkout> [out dir]
#
# Takes a few hours.  Run it under a memory cap, for example
#   systemd-run --user --scope -p MemoryMax=10G scripts/gen_oracles.sh ...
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
#   genvote*                   vote program instructions on consistent towers
#   genblock*                  public block fixtures with the slot state varied
#   genchain                   second slots built on the model's own post-states
#   *-mainnet, *-mainnetp      generated sets with the mainnet feature set
#   mainnet-*                  public fixtures re-run with the mainnet feature set
set -euo pipefail
FD="$(cd "${1:?usage: gen_oracles.sh <firedancer> <test-vectors> [out]}" && pwd)"
TV="$(cd "${2:?}" && pwd)"
OUT="${3:-$HOME/.cache/svm-lean/generated}"
here="$(cd "$(dirname "$0")/.." && pwd)"
VAS=virtual_address_space_adjustments
TXN_TEMPLATE=0020f0a611cb3456c2101c3fab7faa48b51ecfc7_420478.fix
DM=account_data_direct_mapping
# First fixture of a directory (no pipe: `ls | head` dies of SIGPIPE under
# pipefail).
first() { for f in "$1"/*.fix; do echo "$f"; return; done; }
reb="python3 $here/tools/fd_oracle/rebaseline.py $FD"
gen="python3 $here/tools/fd_oracle/gen_cpi.py $FD $(first "$TV/syscall/fixtures/cpi")"
$reb syscall "$TV/syscall/fixtures/cpi" "$OUT/cpi-vas" $VAS
$reb syscall "$TV/syscall/fixtures/cpi" "$OUT/cpi-vas-dm" $VAS $DM
$reb instr "$TV/instr/fixtures/vm-programs" "$OUT/vmprog-vas" $VAS
$reb instr "$TV/instr/fixtures/vm-programs" "$OUT/vmprog-vas-dm" $VAS $DM
prog="python3 $here/tools/fd_oracle/gen_prog.py $FD $(first "$TV/instr/fixtures/vm-programs")"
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
# The same with the gates that are active on mainnet (no public fixture has
# exactly that set); `=mainnet+` adds the gates pending activation.
$prog "$OUT/genprog-mainnet" 2000 11 =mainnet
$prog "$OUT/genprog-mainnetp" 3000 12 =mainnet+
$gen "$OUT/gencpi-mainnet" 2000 13 =mainnet
$gen "$OUT/gencpi-mainnetp" 2000 14 =mainnet+
python3 "$here/tools/fd_oracle/gen_loader.py" "$FD" \
  "$TV/instr/fixtures/bpf-loader-v3/0014328e5a21619f3c4d4fd69c9029d2df9a34ab_505405.fix" \
  "$OUT/genloader-mainnet" 4000 15 =mainnet
for d in vm-programs system bpf-loader-v3 compute-budget unknown bpf-loader bpf-loader-v2 bpf-loader-v4; do
  $reb instr "$TV/instr/fixtures/$d" "$OUT/mainnet-$d" =mainnet
done
$reb syscall "$TV/syscall/fixtures" "$OUT/mainnet-syscall" =mainnet
# blst as a shared library, so that the vote generator can make valid BLS
# proofs of possession.
mkdir -p "$HOME/.cache/svm-lean/blst"
cc -O2 -fPIC -shared -fno-builtin -o "$HOME/.cache/svm-lean/blst/libblst.so" \
  "$FD/src/third_party/blst/src/server.c" "$FD/src/third_party/blst/build/assembly.S"
# A vote fixture that carries the rent and epoch schedule sysvars.
vote="python3 $here/tools/fd_oracle/gen_vote.py $FD $TV/instr/fixtures/vote/0003df063191c78a383cbd0e3723b1e6d1917653_3247128.fix"
$vote "$OUT/genvote" 6000 1 ~custom_commission_collector ~block_revenue_sharing ~deprecate_legacy_vote_ixs
$vote "$OUT/genvote2" 6000 2 ~custom_commission_collector
$vote "$OUT/genvote3" 8000 4 ~custom_commission_collector ~block_revenue_sharing
$vote "$OUT/genvote-mainnet" 4000 3 =mainnet
$vote "$OUT/genvote4" 3000 5 ~custom_commission_collector
curve="python3 $here/tools/fd_oracle/gen_curve.py $FD $(first "$TV/syscall/fixtures/alt_bn128")"
$curve "$OUT/gencurve" 3000 1
GEN_CURVE_KINDS=p256 $curve "$OUT/gencurve-p256" 2000 1 ~secp256r1_syscall_enabled
GEN_CURVE_KINDS=p256 $curve "$OUT/gencurve-p256-2" 4000 2 ~secp256r1_syscall_enabled
GEN_CURVE_KINDS=p256 $curve "$OUT/gencurve-p256-3" 2000 3 ~secp256r1_syscall_enabled
python3 "$here/tools/fd_oracle/gen_big_mod_exp.py" "$FD" \
  "$(first "$TV/syscall/fixtures/alt_bn128")" "$OUT/gen-big-mod-exp" 1000 1
# A transaction fixture that carries the rent, clock, slot hashes and recent
# blockhashes sysvars.
txn="python3 $here/tools/fd_oracle/gen_txn.py $FD $TV/txn/fixtures/$TXN_TEMPLATE"
$txn "$OUT/gentxn" 3000 1 ~relax_fee_payer_constraint ~relax_post_exec_min_balance_check
$txn "$OUT/gentxn2" 3000 2 ~relax_fee_payer_constraint ~relax_post_exec_min_balance_check ~define_ltds_fee_only_semantics
blk="python3 $here/tools/fd_oracle/gen_block.py $FD $TV/block/fixtures"
$blk "$OUT/genblock" 300 1 ~custom_commission_collector ~relax_post_exec_min_balance_check
$blk "$OUT/genblock2" 3000 2 ~custom_commission_collector ~relax_post_exec_min_balance_check ~block_revenue_sharing
$blk "$OUT/genblock3" 1500 3 ~custom_commission_collector ~relax_post_exec_min_balance_check ~block_revenue_sharing
$blk "$OUT/genblock4" 1500 4 custom_commission_collector ~relax_post_exec_min_balance_check ~block_revenue_sharing
t="$here/.lake/build/bin/svm-test"
for d in genvote genvote2 genvote3 genvote4 genvote-mainnet; do "$t" instrfx "$OUT/$d" 2>&1 | tail -1; done
for d in gentxn gentxn2; do "$t" txn "$OUT/$d" 2>&1 | tail -1; done
"$t" syscall "$OUT/gencurve" 2>&1 | tail -1
for d in gencurve-p256 gencurve-p256-2 gencurve-p256-3; do "$t" syscall "$OUT/$d" 2>&1 | tail -1; done
"$t" syscall "$OUT/gen-big-mod-exp" 2>&1 | tail -1
for d in genblock genblock2 genblock3 genblock4; do "$t" block "$OUT/$d" 2>&1 | tail -1; done
# Second slots: the model's state after each public block becomes the input
# of a following block, which Firedancer executes.
"$t" blockdump "$TV/block/fixtures" "$OUT/post-block"
python3 "$here/tools/fd_oracle/gen_chain.py" "$FD" "$TV/block/fixtures" "$OUT/post-block" "$OUT/genchain" 1
"$t" block "$OUT/genchain" 2>&1 | tail -1
"$t" chain "$TV/block/fixtures" "$OUT/genchain" 2>&1 | tail -1
for d in cpi-vas cpi-vas-dm gencpi-legacy gencpi-vas gencpi-vasdm gencpi-mainnet gencpi-mainnetp mainnet-syscall; do "$t" syscall "$OUT/$d" 2>&1 | tail -1; done
for d in vmprog-vas vmprog-vas-dm genprog-legacy genprog-vas genprog-vasdm genloader \
    genprog-mainnet genprog-mainnetp genloader-mainnet mainnet-vm-programs mainnet-system \
    mainnet-bpf-loader-v3 mainnet-compute-budget mainnet-unknown mainnet-bpf-loader \
    mainnet-bpf-loader-v2 mainnet-bpf-loader-v4; do "$t" instrfx "$OUT/$d" 2>&1 | tail -1; done
