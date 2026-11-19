#!/usr/bin/env bash
# Build the combined theorems against Carlo's VM without mixing its Svm
# oleans with main's. The two shared helper sources compile in both models.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
if [[ $# != 1 ]]; then
  echo "usage: scripts/p_token/check_carlo.sh <ptoken-checkout>" >&2
  exit 64
fi
cd "$1"
upstream=$(git rev-parse --show-toplevel)
cd "$upstream"
cmp -- "$root/lean-toolchain" lean-toolchain
elf="$root/examples/p-token/spl_p_token-1.0.0.so"
cmp -- "$elf" programs/external/p_token.so

# Limit simultaneous elaboration of the large generated handler models.
for module in Executor TransferChecked MintTo MintToChecked Burn BurnChecked; do
  echo "Building Svm.Examples.PTokenAny.$module"
  lake --log-level=error build "Svm.Examples.PTokenAny.$module"
done
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch/Carlo"
export LEAN_PATH="$(lake env printenv LEAN_PATH):$scratch"

for module in WordBalance FlatWriteback; do
  # Lean resolves every module sharing a root namespace in one directory.
  # Use Carlo.* module names here and keep Svm.* bound to the upstream VM.
  cp -- "$root/Svm/Proof/$module.lean" "$scratch/Carlo/$module.lean"
  lean -DwarningAsError=true -R "$scratch" -o "$scratch/Carlo/$module.olean" "$scratch/Carlo/$module.lean"
done
examples="$root/examples/p-token"
for module in InstructionData Executor Funding OutputSize Conservation RuntimeFunds; do
  lean -DwarningAsError=true -R "$examples" -o "$scratch/Carlo/$module.olean" "$examples/Carlo/$module.lean"
done
lean -DwarningAsError=true --run "$examples/Carlo/Check.lean" "$elf"
echo "Checked six instruction effects against $(git rev-parse HEAD)"
