#!/usr/bin/env bash
# Build both client oracles at their pins. Cargo caches artifacts under .lake.
set -euo pipefail
# Resolve the checkout against the caller's directory before leaving it.
fd=$(realpath "${1:?usage: scripts/test_wire_oracles.sh <firedancer checkout>}")
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
pin=$(awk '$1=="firedancer"{print $2}' PINS)
# Build the pinned parser and verifier even when the caller is on another branch.
git -C "$fd" archive "$pin" src/ballet src/util src/third_party | tar -x -C "$tmp"
b="$tmp/src/ballet"
${CC:-cc} -std=gnu17 -O2 -DFD_HAS_INT128=1 -ffunction-sections -fdata-sections -I"$tmp" \
  scripts/wire_oracle/firedancer.c "$b/txn/fd_txn_parse.c" "$b/sha512/fd_sha512.c" \
  "$b"/ed25519/{fd_ed25519_user,fd_curve25519,fd_curve25519_scalar,fd_f25519}.c \
  -Wl,--gc-sections -o "$tmp/fd-wire"
target="${CARGO_TARGET_DIR:-$PWD/.lake/wire-oracle}"
cargo build --manifest-path scripts/wire_oracle/Cargo.toml --target-dir "$target" --release --locked
python3 scripts/wire_oracle/test.py "$tmp/fd-wire" "$target/release/wire-oracle" "$b/txn/fixtures"
