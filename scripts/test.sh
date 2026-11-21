#!/usr/bin/env bash
# Build everything and run the conformance oracles.
# usage: scripts/test.sh <path to firedancer checkout>
set -euo pipefail
FD="$(realpath "${1:?usage: scripts/test.sh <path to firedancer checkout>}")"
cd "$(dirname "$0")/.."
scripts/check_layers.sh
lake build
lake env lean scripts/ExecAudit.lean
lake env lean --run scripts/EpochStake.lean
python3 scripts/test_gap.py
lake env lean --run scripts/ZkElGamal.lean
python3 scripts/test_wire.py
scripts/test_wire_oracles.sh "$FD"
scripts/test_slot_limits.sh "$FD"
.lake/build/bin/svm-test instr "$FD/src/flamenco/vm/instr_test"
