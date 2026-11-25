#!/usr/bin/env python3
"""Block replay benchmark: run, record, report.

    bench.py run [--label L] [--reps N] [--perf] [--blocks DIR] [--only NAME ...]
    bench.py report [--out FILE]
    bench.py list

`run` times the model on the mainnet blocks listed in `bench/blocks.json`
(`svm-test bench`, one process per repetition, pinned with `taskset` when it
exists: by default one thread on one core, or `--threads N` on `--cpus LIST`) and writes `bench/results/<time>_<label>.json`: the
git commit, machine and toolchain, the wall time of each phase per
repetition, and per transaction the fastest time seen.  With `--perf` one
more repetition runs under `perf record` and the hottest functions are kept.

`report` renders every recorded run into one self-contained HTML page
(`bench/report.html`): totals over the runs, phase breakdown, the selected
run against a baseline, per-transaction and per-program cost.

The blocks themselves are large (hundreds of MB) and are not in the
repository; `bench/blocks.json` names them with their SHA-256 and
`--blocks` (default `$SVM_BENCH_BLOCKS` or `~/.cache/svm-lean/bench-blocks`)
says where they are.  A run refuses a block whose hash differs, so that
numbers from different machines are about the same input.
"""
import argparse, datetime, hashlib, json, os, platform, re, shutil, statistics, subprocess, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
BENCH = os.path.join(ROOT, "bench")
RESULTS = os.path.join(BENCH, "results")
MANIFEST = os.path.join(BENCH, "blocks.json")
PHASES = ["parse", "verify", "prepare", "execute", "commit", "footer", "finalize"]
# Names for the report; a program not listed is shown by its first bytes.
PROGRAMS = {
    "11111111111111111111111111111111": "System",
    "ComputeBudget111111111111111111111111111111": "Compute Budget",
    "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA": "SPL Token",
    "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb": "Token-2022",
    "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL": "Associated Token",
    "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr": "Memo",
    "Vote111111111111111111111111111111111111111": "Vote",
    "Stake11111111111111111111111111111111111111": "Stake",
    "BPFLoaderUpgradeab1e11111111111111111111111": "BPF Loader v3",
    "AddressLookupTab1e1111111111111111111111111": "Address Lookup Table",
    "Ed25519SigVerify111111111111111111111111111": "Ed25519 precompile",
    "KeccakSecp256k11111111111111111111111111111": "Secp256k1 precompile",
}

def sh(cmd, **kw):
    try: return subprocess.run(cmd, capture_output=True, text=True, **kw).stdout.strip()
    except OSError: return ""

def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 22), b""): h.update(chunk)
    return h.hexdigest()

def cpu_model():
    try:
        for line in open("/proc/cpuinfo"):
            if line.startswith("model name"): return line.split(":", 1)[1].strip()
    except OSError: pass
    return platform.processor()

def blocks_dir(arg):
    return arg or os.environ.get("SVM_BENCH_BLOCKS") or os.path.expanduser("~/.cache/svm-lean/bench-blocks")

def perf_top(binary, ctx, footer, prefix, n=40):
    """Hottest functions of one run, by self time."""
    data = os.path.join(BENCH, ".perf.data")
    r = subprocess.run(prefix + ["perf", "record", "-q", "-o", data, binary, "bench", ctx, footer],
                       capture_output=True, text=True)
    if r.returncode != 0: return [], (r.stderr.strip().splitlines() or ["perf record failed"])[-1]
    out = sh(["perf", "report", "-i", data, "--stdio", "--no-children", "--sort", "symbol", "--percent-limit", "0.3"])
    rows = []
    for line in out.splitlines():
        m = re.match(r"\s*([0-9.]+)%\s+\[.\]\s+(.*)", line)
        if m: rows.append({"pct": float(m.group(1)), "symbol": m.group(2).strip()})
    try: os.remove(data)
    except OSError: pass
    return rows[:n], None

def cmd_run(a):
    binary = a.bin or os.path.join(ROOT, ".lake", "build", "bin", "svm-test")
    if not os.path.exists(binary): sys.exit(f"{binary} missing: lake build svm-test")
    bdir = blocks_dir(a.blocks)
    cpus = a.cpus or str(a.cpu)
    prefix = ["taskset", "-c", cpus] if shutil.which("taskset") else []
    env = dict(os.environ, LEAN_NUM_THREADS=str(a.threads))
    out_blocks = []
    for blk in json.load(open(MANIFEST))["blocks"]:
        if a.only and blk["name"] not in a.only: continue
        ctx, footer = os.path.join(bdir, blk["ctx"]), os.path.join(bdir, blk["footer"])
        if not os.path.exists(ctx): sys.exit(f"{ctx} missing (see bench/README.md)")
        if not a.no_verify and sha256(ctx) != blk["ctx_sha256"]:
            sys.exit(f"{ctx}: SHA-256 differs from bench/blocks.json")
        if not a.no_verify and sha256(footer) != blk["footer_sha256"]:
            sys.exit(f"{footer}: SHA-256 differs from bench/blocks.json")
        wire = os.path.splitext(ctx)[0] + ".wire"
        if os.path.exists(wire) and not a.no_verify and sha256(wire) != blk["wire_sha256"]:
            sys.exit(f"{wire}: SHA-256 differs from bench/blocks.json")
        reps = []
        for i in range(a.reps):
            r = subprocess.run(prefix + [binary, "bench", ctx, footer], capture_output=True, text=True, env=env)
            if r.returncode != 0: sys.exit(f"{blk['name']}: {r.stderr.strip()[-400:]}")
            reps.append(json.loads(r.stdout))
            print(f"{blk['name']} rep {i + 1}/{a.reps}: {reps[-1]['total_ns'] / 1e9:.2f} s"
                  f"{'' if reps[-1]['bank_hash_ok'] else '  BANK HASH MISMATCH'}", flush=True)
        txn = [dict(t) for t in reps[0]["txn"]]
        for t in txn:
            for k in ("exec_ns", "commit_ns"): t[k] = min(r["txn"][t["i"]][k] for r in reps)
        rec = {"name": blk["name"], "slot": reps[0]["slot"], "txns": reps[0]["txns"],
               "description": blk.get("description", ""),
               "bank_hash_ok": all(r["bank_hash_ok"] for r in reps),
               "total_ns": [r["total_ns"] for r in reps],
               "phases_ns": {p: [r["phases_ns"].get(p, 0) for r in reps] for p in PHASES},
               "txn": txn}
        if a.perf:
            rec["perf"], err = perf_top(binary, ctx, footer, prefix)
            if err: print(f"perf: {err}")
        out_blocks.append(rec)
    if not out_blocks: sys.exit("no block selected")
    now = datetime.datetime.now(datetime.timezone.utc)
    commit = sh(["git", "rev-parse", "HEAD"], cwd=ROOT)
    meta = {"id": now.strftime("%Y%m%dT%H%M%SZ"), "label": a.label, "time_utc": now.isoformat(timespec="seconds"),
            "commit": commit, "git_rev": commit[:7],
            "git_dirty": bool(sh(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT)),
            "host": platform.node(), "cpu": cpu_model(), "kernel": platform.release(),
            "lean": open(os.path.join(ROOT, "lean-toolchain")).read().strip(),
            "reps": a.reps, "pinned_cpu": a.cpu if prefix and not a.cpus else None,
            "pinned_cpus": cpus if prefix else None, "threads": a.threads, "binary_sha256": sha256(binary)}
    os.makedirs(RESULTS, exist_ok=True)
    path = os.path.join(RESULTS, f"{meta['id']}_{re.sub(r'[^A-Za-z0-9._-]+', '-', a.label)}.json")
    json.dump({"meta": meta, "blocks": out_blocks}, open(path, "w"), indent=1)
    print(f"wrote {os.path.relpath(path, ROOT)}")
    print(f"commit {commit}{' (uncommitted changes)' if meta['git_dirty'] else ''}")
    for b in out_blocks:
        ph = ", ".join(f"{p} {statistics.median(b['phases_ns'][p]) / 1e9:.2f}" for p in PHASES)
        print(f"  {b['name']}: {statistics.median(b['total_ns']) / 1e9:.2f} s ({b['txns']} txns; {ph})"
              f"{'' if b['bank_hash_ok'] else '  BANK HASH MISMATCH'}")
    print(f"  total: {sum(statistics.median(b['total_ns']) for b in out_blocks) / 1e9:.2f} s")

def load_results():
    runs = []
    if os.path.isdir(RESULTS):
        for fn in sorted(os.listdir(RESULTS)):
            if fn.endswith(".json"): runs.append(json.load(open(os.path.join(RESULTS, fn))))
    return runs

def cmd_list(a):
    for r in load_results():
        m = r["meta"]
        tot = ", ".join(f"{b['name']} {statistics.median(b['total_ns']) / 1e9:.2f}s" for b in r["blocks"])
        print(f"{m['id']}  {m['label']:<24} {m['git_rev']}{'+' if m['git_dirty'] else ' '} {m['host']:<14} {tot}")

def cmd_report(a):
    runs = load_results()
    if not runs: sys.exit("no results: bench.py run first")
    tpl = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "report.html")).read()
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    from fixture_features import b58decode
    names = {b58decode(k)[:8].hex(): v for k, v in PROGRAMS.items()}
    payload = json.dumps({"runs": runs, "phases": PHASES, "names": names}).replace("</", "<\\/")
    out = a.out or os.path.join(BENCH, "report.html")
    open(out, "w").write(tpl.replace("/*DATA*/null", payload))
    print(f"wrote {os.path.relpath(out, ROOT)} ({len(runs)} runs)")

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--label", default="run"); r.add_argument("--reps", type=int, default=1)
    r.add_argument("--perf", action="store_true"); r.add_argument("--blocks"); r.add_argument("--bin")
    r.add_argument("--cpu", type=int, default=2); r.add_argument("--only", nargs="*")
    r.add_argument("--cpus", help="taskset CPU list, e.g. 14-29; overrides --cpu")
    r.add_argument("--threads", type=int, default=1, help="LEAN_NUM_THREADS (default 1)")
    r.add_argument("--no-verify", action="store_true", help="skip the SHA-256 check of the blocks")
    r.set_defaults(f=cmd_run)
    q = sub.add_parser("report"); q.add_argument("--out"); q.set_defaults(f=cmd_report)
    sub.add_parser("list").set_defaults(f=cmd_list)
    a = p.parse_args(); a.f(a)

if __name__ == "__main__":
    main()
