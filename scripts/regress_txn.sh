#!/usr/bin/env bash
# The fixture suites that exercise transaction and block execution, for use
# after a change to the transaction-level spec.  Needs the test vectors and
# generated sets in ~/.cache/svm-lean and three mainnet blocks in
# ~/.cache/svm-lean/v2blocks.
set -uo pipefail
cd "$(dirname "$0")/.."
t=.lake/build/bin/svm-test
c=~/.cache/svm-lean
run() { LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-6} SVM_PAR=3 systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 "$t" "$@" 2>&1 | tail -1 | cut -c1-150; }
run txn $c/test-vectors/txn/fixtures
run txn $c/generated/gentxn
run txn $c/generated/gentxn2
run block $c/test-vectors/block/fixtures
# Historical dumps without the wire sidecars; signed admission has its own
# regression in test_wire.py. Keep this explicitly post-admission.
run mainnet --execution-only $c/v2blocks
