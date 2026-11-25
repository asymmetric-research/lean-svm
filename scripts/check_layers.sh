#!/usr/bin/env bash
# Enforce the import layering described in lakefile.toml.
set -euo pipefail
cd "$(dirname "$0")/.."
fail=0
check() { # check <dir> <allowed import regex>
  while IFS= read -r line; do
    echo "layering violation: $line"; fail=1
  done < <(grep -rnE '^import ' "$1" | grep -vE "import ($2)(\.|$| )" |
    grep -vE '^Svm/Spec/Runtime/AccountStore\.lean:[0-9]+:import Std\.Data\.ExtTreeMap$' || true)
}
check Svm/Spec  'Svm\.Spec'
check Svm/Exec  'Svm\.Spec|Svm\.Exec|Std|Lean'
check Svm/Proof 'Svm\.Spec|Svm\.Proof|Std|Lean'
check Svm/Spec.lean 'Svm\.Spec'
check Svm/Exec.lean 'Svm\.Spec|Svm\.Exec'
if grep -rnE --include='*.lean' '@\[[^]]*(csimp|implemented_by|extern)|\bwithPtrEq\b' Svm/Spec; then fail=1; fi
if grep -rnE --include='*.lean' '@\[[^]]*(implemented_by|extern)|^\s*(private )?unsafe ' Svm/Exec; then fail=1; fi
# The spec must stay unfoldable by proofs: no partial definitions or
# while loops (both compile to opaque fixpoints).
if grep -rnE --include='*.lean' '^\s*(private\s+)?partial def|\bwhile\b' Svm/Spec Svm/Proof; then fail=1; fi
# No sorry and no axioms anywhere.
if grep -rnw --include='*.lean' 'sorry' Svm Main.lean TestMain.lean; then fail=1; fi
if grep -rnE --include='*.lean' '^\s*axiom ' Svm; then fail=1; fi
exit $fail
