#!/usr/bin/env bash
# Mutation check: apply one textual change to a file in a scratch copy of
# the repository, rebuild there, run the given test commands, report.  A
# mutant that no test notices marks a part of the model no oracle covers.
#
# The working tree is never modified.  `mutate.sh --snapshot` copies it to
# ${SVM_MUTATE_TREE:-~/.cache/svm-lean/mutate-tree}-base; every mutant then
# starts from that snapshot in the scratch tree, so the working tree can be
# edited while a batch of mutants runs.
#
# usage: mutate.sh --snapshot
#        mutate.sh <file> <old text> <new text> <test command>...
# Test commands run inside the scratch tree (so `.lake/build/bin/svm-test ...`
# refers to the mutant) and must print a line ending the run with
# "... 0 mismatches ..." when they pass.
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
tree="${SVM_MUTATE_TREE:-$HOME/.cache/svm-lean/mutate-tree}"
base="$tree-base"
if [ "${1:-}" = "--snapshot" ]; then
  mkdir -p "$base"
  rsync -a --delete --exclude .git "$here/" "$base/" || exit 2
  exit 0
fi
[ -d "$base" ] || { echo "mutate: run 'mutate.sh --snapshot' first"; exit 2; }
file="$1"; old="$2"; new="$3"; shift 3
mkdir -p "$tree"
rsync -a --delete "$base/" "$tree/" || exit 2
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
# A mutant can make the model allocate without bound (a loop bound that
# was a guard, say).  Each test runs under a memory cap so that it dies
# alone; dying counts as killed.
cap="${SVM_MUTATE_MEM:-8G}"
run() { if command -v systemd-run >/dev/null; then systemd-run --user --scope -q -p MemoryMax="$cap" -p MemorySwapMax=0 "$@"; else "$@"; fi; }
for t in "$@"; do
  out=$(run $t 2>&1 | tail -1)
  grep -q " 0 mismatches" <<<"$out" || killed=1
done
if [ $killed = 1 ]; then echo "killed:   $label"; else echo "SURVIVED: $label"; fi
