#!/usr/bin/env python3
"""Tabulate the expected outcomes of solfuzz fixtures.

usage: fixture_outcomes.py instr|syscall|txn <fixture dir>

Shows how much of a code path a fixture set can exercise: a set whose
fixtures all fail early says little about what comes later.
"""
import collections, os, sys
from fixture_features import fields, sub

def main():
    kind, d = sys.argv[1], sys.argv[2]
    c = collections.Counter()
    for root, _, files in os.walk(d):
        for fn in files:
            if not fn.endswith(".fix"): continue
            b = open(os.path.join(root, fn), "rb").read()
            out = sub(b, 3) or b""
            got = {f: v for f, w, v in fields(out) if w == 0}
            if kind == "syscall":
                name = sub(sub(sub(b, 2), 3), 1).decode()
                c[(name, f"kind {got.get(12, 0)}", f"error {got.get(1, 0)}")] += 1
            elif kind == "txn":
                c[(f"executed {got.get(1, 0)}", f"txn error {got.get(6, 0)}",
                   f"instr error {got.get(7, 0)}")] += 1
            else:
                c[(f"result {got.get(1, 0)}",)] += 1
    for k, v in sorted(c.items()):
        print(v, *k)

if __name__ == "__main__":
    main()
