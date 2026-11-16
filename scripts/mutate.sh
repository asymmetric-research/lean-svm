#!/usr/bin/env bash
# Mutation check: apply one textual change to a file in a scratch copy of
# the repository, rebuild there, run the given test commands, report.  A
# mutant that no test notices marks a part of the model no oracle covers.
#
# The working tree is never modified: the copy lives in
# ${SVM_MUTATE_TREE:-~/.cache/svm-lean/mutate-tree} and is re-synchronised
# from the working tree before every mutant.
#
# usage: mutate.sh <file> <old text> <new text> <test command>...
# Test commands run inside the copy (so `.lake/build/bin/svm-test ...`
# refers to the mutant) and must print a line ending the run with
# "... 0 mismatches ..." when they pass.
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
tree="${SVM_MUTATE_TREE:-$HOME/.cache/svm-lean/mutate-tree}"
file="$1"; old="$2"; new="$3"; shift 3
mkdir -p "$tree"
rsync -a --delete --exclude .git --exclude '.lake/build/bin/svm-test.orig' "$here/" "$tree/" || exit 2
cd "$tree" || exit 2
python3 - "$file" "$old" "$new" <<'PY' || exit 2
import sys
p, old, new = sys.argv[1:4]
s = open(p).read()
if s.count(old) != 1: sys.exit(f"mutate: text occurs {s.count(old)} times in {p}")
open(p, "w").write(s.replace(old, new))
PY
label="$(head -1 <<<"$old" | cut -c1-70)"
if ! lake build svm-test >/dev/null 2>&1; then echo "does not build: $label"; exit 2; fi
killed=0
for t in "$@"; do
  out=$($t 2>&1 | tail -1)
  grep -q " 0 mismatches" <<<"$out" || killed=1
done
if [ $killed = 1 ]; then echo "killed:   $label"; else echo "SURVIVED: $label"; fi
