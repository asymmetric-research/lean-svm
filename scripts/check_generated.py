#!/usr/bin/env python3
"""Replay generated .fix suites on both validators, then check their effects with Lean.

Usage: check_generated.py GENERATED FD.so AGAVE.so NEW_REPORT_DIR
Each validator gets the original input bytes (no schema conversion). Byte-identical
effects share the baseline Lean check. Differing encodings are checked through
the same Lean observable comparison; a byte difference alone isn't a mismatch.
Skipped Lean cases, missing native effects and worker failures are reported.
"""
import argparse
import ctypes
import hashlib
import json
import multiprocessing
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools/fd_oracle"))
from rebaseline import encode, fields


def harness(name):
    if "block" in name or name.startswith(("gendeploy", "genchain")):
        return "block", "block"
    if name.startswith(("gentxn", "genseq", "check-txn")):
        return "txn", "txn"
    if any(s in name for s in ("syscall", "cpi", "curve", "big-mod-exp")):
        return "syscall", "vm_syscall"
    if name.startswith(("vmprog", "genprog", "genvote", "genloader", "mainnet-")):
        return "instrfx", "instr"
    raise ValueError(f"unknown fixture suite {name}")


def native(conn, library, symbol, dest):
    lib = ctypes.CDLL(str(library))
    lib.sol_compat_init(ctypes.c_int(4))
    fn = getattr(lib, f"sol_compat_{symbol}_execute_v1")
    size_t = ctypes.c_ulong
    fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(size_t), ctypes.c_void_p, size_t]
    fn.restype = ctypes.c_int
    buf = ctypes.create_string_buffer(64 << 20)
    conn.send("ready")
    while (path := conn.recv()) is not None:
        fs = fields(path.read_bytes())
        inputs = [v for f, w, v in fs if f == 2 and w == 2]
        expected = [v for f, w, v in fs if f == 3 and w == 2]
        if len(inputs) != 1 or len(expected) > 1:
            conn.send("bad fixture")
            continue
        inp = inputs[0]
        size = size_t(len(buf))
        if not fn(buf, ctypes.byref(size), inp, len(inp)):
            conn.send("no effects" if expected else "both absent")
            continue
        actual = buf[:size.value]
        if expected == [actual]:
            conn.send("identical")
        else:
            target = dest / path.name
            if target.exists():
                raise ValueError(f"duplicate fixture basename: {path.name}")
            target.write_bytes(encode([(f, w, v) for f, w, v in fs if f != 3] + [(3, 2, actual)]))
            conn.send("different" if expected else "unexpected effects")
    lib.sol_compat_fini()


def replay(paths, library, symbol, dest, errors):
    counts = {}
    proc = None
    for path in paths:
        if proc is None:
            conn, child = multiprocessing.Pipe()
            proc = multiprocessing.Process(target=native, args=(child, library, symbol, dest))
            proc.start()
            child.close()
            if conn.recv() != "ready":
                raise RuntimeError(f"could not initialize {library}")
        try:
            conn.send(path)
            status = conn.recv()
        except (EOFError, BrokenPipeError, ConnectionResetError):
            proc.join()
            status = f"worker exit {proc.exitcode}"
            conn.close()
            proc = None
        counts[status] = counts.get(status, 0) + 1
        if status not in ("identical", "both absent"):
            print(status, path, file=errors)
    if proc is not None:
        conn.send(None)
        proc.join()
        conn.close()
        if proc.exitcode:
            raise RuntimeError(f"validator shutdown failed: {proc.exitcode}")
    return counts


def model(binary, kind, directory, log):
    with log.open("w") as out:
        result = subprocess.run([binary, kind, directory], stdout=out, stderr=subprocess.STDOUT)
    summary = log.read_text().splitlines()[-1:]
    return {"exit": result.returncode, "summary": "".join(summary)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("generated", "firedancer", "agave", "report"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    args.report.mkdir()
    binary = ROOT / ".lake/build/bin/svm-test"
    def fingerprint(path):
        with path.open("rb") as f:
            digest = hashlib.file_digest(f, "sha256").hexdigest()
        return {"path": str(path.resolve()), "sha256": digest}

    provenance = {name: fingerprint(path) for name, path in
                  (("lean", binary), ("firedancer", args.firedancer), ("agave", args.agave))}
    (args.report / "binaries.json").write_text(json.dumps(provenance, indent=2) + "\n")
    suites = sorted(d for d in args.generated.iterdir() if d.is_dir() and d.name != "post-block")
    if not suites:
        raise ValueError("no generated suites")
    failed = False
    for suite in suites:
        kind, symbol = harness(suite.name)
        files = sorted(suite.rglob("*.fix"))
        if not files:
            raise ValueError(f"empty suite {suite}")
        base = model(binary, kind, suite, args.report / f"{suite.name}.lean.log")
        failed |= base["exit"] != 0
        for name in ("firedancer", "agave"):
            stem = f"{suite.name}.{name}"
            with tempfile.TemporaryDirectory(prefix="validator-effects-") as scratch, (
                args.report / f"{stem}.cases"
            ).open("w") as cases:
                counts = replay(files, getattr(args, name).resolve(), symbol, Path(scratch), cases)
                different = None
                if counts.get("different") or counts.get("unexpected effects"):
                    different = model(binary, kind, scratch, args.report / f"{stem}.lean.log")
                    failed |= different["exit"] != 0
                failed |= any(k not in {"identical", "different", "both absent"} for k in counts)
                record = dict(suite=suite.name, target=name, fixtures=len(files), native=counts,
                              embedded=base, changed_effects=different)
                with (args.report / "summary.jsonl").open("a") as out:
                    print(json.dumps(record), file=out)
                print(stem, counts, flush=True)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
