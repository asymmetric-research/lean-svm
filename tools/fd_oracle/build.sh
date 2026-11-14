#!/usr/bin/env bash
# Build fd_vm_oracle against a Firedancer checkout, reusing the compile
# and link lines of its test_vm_instr unit test.
# usage: build.sh <firedancer checkout> [CC]   -> prints the binary path
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
FD="$(cd "${1:?usage: build.sh <firedancer checkout> [CC]}" && pwd)"
CC="${2:-clang}"
cd "$FD"
make -j CC="$CC" test_vm_instr >/dev/null
obj="$(make --silent CC="$CC" objdir)"
out="$here/../../.lake/fd_oracle"; mkdir -p "$out"
plan="$(make -n -W src/flamenco/vm/test_vm_instr.c CC="$CC" test_vm_instr)"
cc_line="$(grep -m1 -E -- '-c src/flamenco/vm/test_vm_instr\.c' <<<"$plan" | sed 's/ && mv .*//')"
ld_line="$(grep -F -- "unit-test/test_vm_instr" <<<"$plan" | grep -m1 -F -- "$CC -L" | sed 's/^mkdir [^&]*&& *//')"
cc_line="$(sed -E 's/ -M[DP]\b//g; s/ -MF [^ ]+//g; s/ -MT "[^"]+"//g' <<<"$cc_line")"
cc_line="${cc_line/-c src\/flamenco\/vm\/test_vm_instr.c/-Isrc -c $here/fd_vm_oracle.c}"
cc_line="$(sed -E "s# -o $obj/obj/flamenco/vm/test_vm_instr\.o# -o $out/fd_vm_oracle.o#" <<<"$cc_line")"
ld_line="${ld_line//$obj\/obj\/flamenco\/vm\/test_vm_instr.o/$out/fd_vm_oracle.o}"
ld_line="$(sed -E "s# -o [^ ]*unit-test/test_vm_instr[^ ]*# -o $out/fd_vm_oracle#; s/ && mv .*//" <<<"$ld_line")"
eval "$cc_line"
eval "$ld_line"
echo "$out/fd_vm_oracle"
