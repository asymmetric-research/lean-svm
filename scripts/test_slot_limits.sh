#!/usr/bin/env bash
# Differential regression for slot-time reductions and cost admission.
# Run after lake build; uses the actual Firedancer C implementations.
set -euo pipefail
FD="$(realpath "${1:?usage: scripts/test_slot_limits.sh <firedancer checkout>}")"
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
${CC:-cc} -std=gnu17 -O2 -ffunction-sections -fdata-sections -I"$FD" \
  scripts/slot_limits_oracle.c -Wl,--gc-sections -o "$tmp/oracle"
"$tmp/oracle" > "$tmp/cases"
lake env lean --run scripts/SlotLimits.lean "$tmp/cases"
