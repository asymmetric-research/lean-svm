#!/usr/bin/env bash
# Keep generating Firedancer-oracle fixtures with fresh seeds and run the
# model on them; a batch that matches is deleted, one that does not is kept.
#
# usage: fuzz_loop.sh <firedancer checkout> <test-vectors checkout> [first seed] [batch size]
#
# One generator and one model run at a time, under a memory cap.  Progress
# in <out>/progress.log, kept batches in <out>/<kind>-<seed>.  Stop it by
# creating <out>/stop.  Needs libfd_exec_sol_compat.so (see gen_oracles.sh).
set -uo pipefail
FD="$(cd "${1:?usage: fuzz_loop.sh <firedancer> <test-vectors> [seed] [batch]}" && pwd)"
TV="$(cd "${2:?}" && pwd)"
seed="${3:-1000}"; n="${4:-400}"
OUT="${FUZZ_OUT:-$HOME/.cache/svm-lean/fuzz}"
here="$(cd "$(dirname "$0")/.." && pwd)"
t="$here/.lake/build/bin/svm-test"
o="$here/tools/fd_oracle"
mkdir -p "$OUT"
first() { for f in "$1"/*.fix; do echo "$f"; return; done; }
cap() { systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 "$@"; }
# kind, svm-test command, generator command line (out dir, count and seed appended)
batch() {
  local kind="$1" cmd="$2"; shift 2
  local d="$OUT/$kind-$seed"
  rm -rf "$d"
  cap "$@" "$d" "$n" "$seed" "${FEATURES[@]}" > "$d.gen.log" 2>&1 || true
  local made; made=$(ls "$d" 2>/dev/null | wc -l)
  local res; res=$(LEAN_NUM_THREADS=4 SVM_PAR=2 cap "$t" "$cmd" "$d" 2>&1 | tail -1 | cut -c1-160)
  echo "$(date -u +%FT%TZ) $kind seed $seed: $made fixtures; $res" >> "$OUT/progress.log"
  if [[ "$res" == *" 0 mismatches"* ]]; then rm -rf "$d" "$d.gen.log"; fi
}
while [ ! -e "$OUT/stop" ]; do
  # Alternate between the mainnet feature set and gates in flux.
  if (( seed % 2 == 0 )); then FEATURES=(=mainnet); else FEATURES=(=mainnet+); fi
  batch genprog instrfx python3 "$o/gen_prog.py" "$FD" "$(first "$TV/instr/fixtures/vm-programs")"
  batch gencpi syscall python3 "$o/gen_cpi.py" "$FD" "$(first "$TV/syscall/fixtures/cpi")"
  batch genloader instrfx python3 "$o/gen_loader.py" "$FD" \
    "$TV/instr/fixtures/bpf-loader-v3/0014328e5a21619f3c4d4fd69c9029d2df9a34ab_505405.fix"
  batch genvote instrfx python3 "$o/gen_vote.py" "$FD" \
    "$TV/instr/fixtures/vote/0003df063191c78a383cbd0e3723b1e6d1917653_3247128.fix"
  FEATURES=(~relax_fee_payer_constraint ~relax_post_exec_min_balance_check ~define_ltds_fee_only_semantics)
  batch gentxn txn python3 "$o/gen_txn.py" "$FD" \
    "$TV/txn/fixtures/0020f0a611cb3456c2101c3fab7faa48b51ecfc7_420478.fix"
  FEATURES=(~custom_commission_collector ~relax_post_exec_min_balance_check ~block_revenue_sharing)
  batch genblock block python3 "$o/gen_block.py" "$FD" "$TV/block/fixtures"
  seed=$((seed + 1))
done
