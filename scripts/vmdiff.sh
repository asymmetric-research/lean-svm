#!/usr/bin/env bash
# Differential test of the sBPF core against Firedancer's own VM.
# usage: scripts/vmdiff.sh <firedancer checkout> [count=50000] [seed=1]
set -euo pipefail
cd "$(dirname "$0")/.."
FD="${1:?usage: scripts/vmdiff.sh <firedancer checkout> [count] [seed]}"
count="${2:-50000}"; seed="${3:-1}"
oracle="$(tools/fd_oracle/build.sh "$FD" | tail -1)"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
python3 tools/fd_oracle/gen.py "$oracle" "$count" "$seed" > "$tmp/cases"
"$oracle" --log-path "" < "$tmp/cases" > "$tmp/expected" 2>/dev/null
lake build svm-test >/dev/null
.lake/build/bin/svm-test vmdiff "$tmp/cases" "$tmp/expected"
