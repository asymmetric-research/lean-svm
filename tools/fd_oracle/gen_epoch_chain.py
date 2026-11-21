#!/usr/bin/env python3
"""Regenerate the cross-epoch CI vector using the Firedancer pin.

gen_epoch_chain.py <firedancer repo> <test-vectors repo> <scratch dir> <output dir>
The scratch source and build are isolated from the reference checkout.
"""
import ctypes
import gzip
import json
import struct
import pathlib
import os
import subprocess
import sys
import tarfile
from rebaseline import encode
from fixture_features import fields, sub, b58decode
from gen_block import enc_acct, parse_acct, epoch_of, EPOCH_REWARDS, EPOCH_SCHEDULE


def main():
    fd, vectors, src, out = map(pathlib.Path, sys.argv[1:])
    here = pathlib.Path(__file__).resolve().parent
    pins = dict(line.split() for line in (here.parents[1] / "PINS").read_text().splitlines() if not line.startswith("#"))
    src.mkdir(parents=True, exist_ok=True)
    with subprocess.Popen(["git", "-C", fd, "archive", pins["firedancer"]], stdout=subprocess.PIPE) as p:
        with tarfile.open(fileobj=p.stdout, mode="r|") as tar:
            tar.extractall(src, filter="data")
        if p.wait():
            raise RuntimeError("Firedancer archive failed")
    tests = src / "src/flamenco/runtime/tests"
    def replace(file, old, new):
        text = file.read_text()
        assert text.count(old) == 1
        file.write_text(text.replace(old, new))
    replace(tests/"fd_solfuzz.c", "bank_max = 2UL", "bank_max = 8UL")
    replace(tests/"fd_block_harness.c", "/* Start saving block exec results */",
            (here/"epoch_chain.inc").read_text() + "\n    /* Start saving block exec results */")
    obj = subprocess.check_output(["make", "--silent", "CC=clang", "objdir"], cwd=src, text=True).strip()
    lib = pathlib.Path(obj) / "lib/libfd_exec_sol_compat.so"
    subprocess.run(["make", "-j12", "CC=clang", str(lib)], cwd=src, check=True)
    # A complete, independently generated reward-rounding state from the corpus.
    fx = subprocess.check_output(["git", "-C", vectors, "show",
        pins["test-vectors"]+":block/fixtures/edge_case_rounding.fix"])
    ctx = sub(fx, 2)
    bank = fields(sub(ctx, 6))
    slot = next(v for k,w,v in bank if k == 4)
    bank = encode([(k,w,slot-1 if k == 4 else slot-2 if k == 5 else v) for k,w,v in bank])
    # Request activation of integer inflation. The first block prepopulates
    # it without changing its account; the boundary must write its exact slot.
    gate = b58decode("7AzqUCKQjoCKhWDDHgEYkTY8iRwWtuuxHogcmx1UJzR8")
    rows = [(k,w,bank if k == 6 else v) for k,w,v in fields(ctx)
            if k != 1 and not (k == 2 and sub(v,1) == gate)]
    rows.append((2,2,enc_acct(dict(key=gate, owner=b58decode("Feature111111111111111111111111111111111111"),
                                   data=bytes(9), lamports=100000000, executable=False))))
    # Exercise the complete mainnet-capture reader too. Materialize precisely
    # the slot-zero feature accounts the block harness implicitly creates,
    # with an explicit feature account overriding the synthetic one.
    feature_map = json.loads((src/"src/flamenco/features/feature_map.json").read_text())
    explicit = {sub(v,1) for k,_,v in rows if k == 2}
    active = set()
    for k,w,v in fields(sub(bank,16)):
        if k == 1:
            active.update(x[0] for x in struct.iter_unpack("<Q",v))
    for f in feature_map:
        key = b58decode(f["pubkey"])
        enabled = int.from_bytes(key[:8],"little") in active
        rows.append((102,1,struct.pack("<Q",0 if enabled else 2**64-1)))
        if enabled and key not in explicit:
            rows.append((2,2,enc_acct(dict(key=key, owner=b58decode("Feature111111111111111111111111111111111111"),
                data=b"\1"+bytes(8), lamports=100000000, executable=False))))
    for k,_,v in fields(bank):
        if k not in (17,18):
            continue
        s = {i:x for i,_,x in fields(v)}
        commission = s.get(4,0)
        if s.get(6,0) != 2:
            commission = commission // 100 % 256 * 100
        rows.append((101,2,bytes([k-16])+s[1]+s[2]+struct.pack("<Q",s.get(3,0))
                     +bytes(48)+struct.pack("<HB",commission,0)))
    ns = int.from_bytes(sub(bank,7),"little")
    rows.extend([(103,1,struct.pack("<Q",ns)),(104,1,struct.pack("<d",365.242199*24*60*60*1e9/ns)),(100,0,1)])
    ctx = encode(rows)
    out.mkdir(parents=True, exist_ok=True)
    def run(name, ctx):
        (out/f"{name}.ctx.gz").write_bytes(gzip.compress(ctx, mtime=0))
        pid = os.fork()
        if not pid:
            os.environ["SVM_EPOCH_CHAIN_OUT"] = str((out/f"{name}.expected").resolve())
            if name == "resume":
                os.environ["SVM_RESUME_PARTITIONS"] = "1"
            ref = ctypes.CDLL(str((src/lib).resolve()))
            ref.sol_compat_init(4)
            buf = ctypes.create_string_buffer(16 << 20)
            size = ctypes.c_ulong(len(buf))
            # The native protobuf reader ignores the capture extension.
            ref.sol_compat_block_execute_v1(buf, ctypes.byref(size), ctx, ctypes.c_ulong(len(ctx)))
            os._exit(1)
        if os.waitpid(pid, 0)[1]:
            raise RuntimeError(f"reference failed on {name}")
    run("epoch", ctx)
    name = "12fb4aba21bab15da4b7af4f6dbe87a4ec9b423d57a1f33ec08ce759c041f2cc.fix"
    fx = subprocess.check_output(["git", "-C", vectors, "show", pins["test-vectors"]+":block/fixtures/"+name])
    rows = []
    parts = fields(sub(fx,2))
    schedule = next(parse_acct(v)["data"] for k,w,v in parts if k == 2 and sub(v,1) == EPOCH_SCHEDULE)
    for k,w,v in parts:
        if k == 1:
            continue
        if k == 2 and sub(v,1) == EPOCH_REWARDS:
            a = parse_acct(v)
            a["data"] = a["data"][:8] + (2).to_bytes(8,"little") + a["data"][16:]
            v = enc_acct(a)
        if k == 6:
            bank = fields(v)
            rewarded = epoch_of(schedule,next(x for i,_,x in bank if i == 4))-1
            def credits(row):
                fs = fields(row)
                last = next(x for i,_,x in reversed(fs) if i == 5)
                ec = encode([(1,0,rewarded)] + [(i,w,x) for i,w,x in fields(last) if i != 1])
                return encode([(i,w,x) for i,w,x in fs if i != 5] + [(5,2,ec)])
            # The random template's last credits are in the future. Give
            # each validator earned credits so both partitions actually pay.
            v = encode([(i,w,credits(x) if i == 17 else x) for i,w,x in bank])
        rows.append((k,w,v))
    run("resume", encode(rows))


if __name__ == "__main__":
    main()
