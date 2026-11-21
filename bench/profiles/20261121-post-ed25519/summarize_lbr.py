"""Summarize `perf script --ns -F comm,pid,tid,time,event,period,ip,sym,dso`.

With a probe log, attribute samples by the CLOCK_MONOTONIC `span` lines.
Counts are sampled user cycle periods, not calls or elapsed nanoseconds.
"""

import argparse
from collections import Counter
import json
import re
from statistics import median


CATEGORIES = {
    "image load, verify or decoded table":
        r"Exec_prepareImage|Exec_Loader_|Svm_Elf_|Svm_Decoded_prepare|Svm_verifyInstr|Svm_verifyFrom",
    "ELF or loader": r"Exec_Loader_|Svm_Elf_",
    "verify instruction stream": r"Svm_verifyInstr|Svm_verifyFrom",
    "prepare decoded table": r"Svm_Decoded_prepare",
    "VM step": r"Svm_stepPrepared|Svm_execFast",
    "CPI": r"Sys_invokeSigned|Exec_Syscalls_invokeSigned",
    "lattice hash or BLAKE3": r"Svm_Crypto_Blake3|Svm_LtHash_",
    "wire or Ed25519": r"Exec_Ed25519_|Exec_Field25519_|SignedDump_admitFrom|Wire_verify",
    "epoch reward calculation": r"Epoch_calculate",
    "epoch vote index": r"Epoch_indexedVotes",
    "BLS G1 subgroup multiplication": r"Bls12381_g1Mul_go",
}
HEADER = re.compile(r"(\d+)\.(\d+):\s+(\d+) cpu_core/cycles/u:")
FRAME = re.compile(r"^\s*[0-9a-f]+\s+(.+) \(.+\)\s*$")
SPAN = re.compile(r"span slot=(\d+) (aligned|indexed)=(\w+) start=(\d+) end=(\d+)")


def samples(lines):
    header = None
    frames = []
    for line in lines:
        if m := HEADER.search(line):
            if header is not None:
                yield (*header, frames)
            sec, frac, period = m.groups()
            header = (int(sec) * 10**9 + int(frac.ljust(9, "0")), int(period))
            frames = []
        elif header is not None and (m := FRAME.match(line)):
            frames.append(m[1])
    if header is not None:
        yield (*header, frames)


def summarize(lines, spans):
    groups = {}
    patterns = {k: re.compile(v) for k, v in CATEGORIES.items()}
    for t, w, frames in samples(lines):
        group = next((k for lo, hi, k in spans if lo <= t < hi), None) if spans else "whole process"
        if group is None:
            continue
        depths, leaves, incl = groups.setdefault(group, ([], Counter(), Counter()))
        depths.append(len(frames))
        leaves[frames[0] if frames else "[no stack]"] += w
        stack = " ".join(frames)
        for k, pat in patterns.items():
            if pat.search(stack):
                incl[k] += w
    result = {}
    for k, (depths, leaves, incl) in groups.items():
        total = sum(leaves.values())
        result[k] = {
            "samples": len(depths), "cycles": total, "median_depth": median(depths),
            "empty_stacks": depths.count(0),
            "inclusive_pct": {n: round(100 * incl[n] / total, 2) for n in patterns},
            "top_leaf_pct": {n: round(100 * v / total, 2) for n, v in leaves.most_common(12)},
        }
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stacks", type=argparse.FileType("r"))
    ap.add_argument("--spans", type=argparse.FileType("r"))
    args = ap.parse_args()
    spans = [(int(lo), int(hi), f"{s}:{kind}={v}") for s, kind, v, lo, hi
             in SPAN.findall(args.spans.read())] if args.spans else []
    if args.spans and not spans:
        ap.error("no monotonic spans in the supplied log")
    print(json.dumps(summarize(args.stacks, spans), indent=2))
