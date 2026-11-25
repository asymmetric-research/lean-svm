#!/usr/bin/env bash
# Build the combined theorems against the ptoken branch's VM without mixing
# its Svm oleans with main's. Shared proof sources compile in both models.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
if [[ $# != 1 ]]; then
  echo "usage: scripts/p_token/check_ptoken_vm.sh <ptoken-checkout>" >&2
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
mkdir -p "$scratch/ProofFunds/Lib"
export LEAN_PATH="$(lake env printenv LEAN_PATH):$scratch"
examples="$root/examples/p-token"
lean -DwarningAsError=true -R "$examples" -o "$scratch/ProofFunds/AlignedStep.olean" "$examples/ProofFunds/AlignedStep.lean"

# Only proof-library imports change names. The Svm.Spec dependencies always
# resolve to the runtime whose deserialization and execution are being proved.
for module in WordBalance FlatWriteback Lib/Array Lib/StateLogic AccountRules AccountRefs AlignedRecord RecordWriteback AlignedSlots; do
  {
    if [[ "$module" == AlignedRecord ]]; then
      echo 'import ProofFunds.AlignedStep'
    fi
    sed 's/^import Svm\.Proof\./import ProofFunds./' "$root/Svm/Proof/$module.lean"
  } > "$scratch/ProofFunds/$module.lean"
  lean -DwarningAsError=true -R "$scratch" -o "$scratch/ProofFunds/$module.olean" "$scratch/ProofFunds/$module.lean"
done
for module in InstructionData Executor Funding OutputSize Conservation InstructionEffect FieldRules FieldFrame Endpoints NativeFlag RuntimeFunds; do
  lean -DwarningAsError=true -R "$examples" -o "$scratch/ProofFunds/$module.olean" "$examples/ProofFunds/$module.lean"
done
lean -DwarningAsError=true --run "$examples/ProofFunds/Check.lean" "$elf"
echo "Checked six instruction effects against $(git rev-parse HEAD)"
