#!/usr/bin/env bash
# Enforce the import layering described in lakefile.toml.
set -euo pipefail
cd "$(dirname "$0")/.."
fail=0
check() { # check <dir> <allowed import regex>
  while IFS= read -r line; do
    echo "layering violation: $line"; fail=1
  done < <(grep -rnE '^import ' "$1" | grep -vE "import ($2)(\.|$| )" || true)
}
check Svm/Spec  'Svm\.Spec'
check Svm/Proof 'Svm\.Spec|Svm\.Proof|Std|Lean'
# The spec must stay unfoldable by proofs: no partial definitions or
# while loops (both compile to opaque fixpoints).
if grep -rnE --include='*.lean' '^\s*(private\s+)?partial def|\bwhile\b' Svm/Spec Svm/Proof; then fail=1; fi
# No sorry anywhere, and axioms only in the crypto interface.
if grep -rnw --include='*.lean' 'sorry' Svm Main.lean; then fail=1; fi
if grep -rnE --include='*.lean' '^\s*axiom ' Svm | grep -v 'Svm/Spec/Crypto/Iface.lean'; then fail=1; fi
exit $fail
