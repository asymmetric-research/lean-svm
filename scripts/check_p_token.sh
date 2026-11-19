#!/usr/bin/env bash
# Check completed proof components and finite binary regressions.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != '--require-complete' ) ]]; then
  echo 'usage: scripts/check_p_token.sh [--require-complete]' >&2
  exit 64
fi
python3 scripts/p_token/check_artifact.py
scripts/check_layers.sh
lake build SvmProof SvmExamples p-token-check
lake env lean --run scripts/p_token/CheckLoaded.lean
lake env lean --run scripts/p_token/CheckBank.lean
lake env lean scripts/p_token/Audit.lean
.lake/build/bin/p-token-check
python3 scripts/p_token/check_mutation.py
python3 scripts/p_token/check_main_vm.py
echo 'INCOMPLETE: the full p-token no-loss theorem has not been established.'
if [[ "${1:-}" == '--require-complete' ]]; then
  exit 2
fi
