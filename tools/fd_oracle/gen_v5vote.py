#!/usr/bin/env python3
"""Public block fixtures with every V4 vote account rewritten as V5 and
block revenue sharing on; Firedancer's block harness gives the effects."""
import ctypes, os, random, struct, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here); sys.path.insert(0, os.path.join(here, '..', '..', 'scripts'))
from fixture_features import fields, sub, b58decode
from rebaseline import encode, feature_edit
from gen_block import parse_acct, enc_acct
fd, src, dst, count = sys.argv[1:5]  # usage: gen_v5vote.py <firedancer> <block fixture dir> <out dir> <count>
VOTE = b58decode("Vote111111111111111111111111111111111111111")
obj = subprocess.check_output(["make", "--silent", "CC=clang", "objdir"], cwd=fd).decode().strip()
lib = ctypes.CDLL(os.path.join(fd, obj, "lib", "libfd_exec_sol_compat.so")); lib.sol_compat_init(ctypes.c_int(4))
feats = feature_edit(fd, ["block_revenue_sharing", "custom_commission_collector"], random.Random(0))
os.makedirs(dst, exist_ok=True)
buf = ctypes.create_string_buffer(64 << 20)
made = conv = 0
for n in sorted(os.listdir(src)):
    if made >= int(count): break
    fix = open(os.path.join(src, n), 'rb').read()
    inp = sub(fix, 2); meta = next((v for f, w, v in fields(fix) if f == 1), b"")
    accts = [parse_acct(v) for f, w, v in fields(inp) if f == 2]
    c = 0
    for a in accts:
        d = a["data"]
        if a["owner"] == VOTE and len(d) == 3762 and struct.unpack_from("<I", d, 0)[0] == 3:
            pending = struct.unpack_from("<Q", d, 136)[0]
            v5 = bytearray(951)
            struct.pack_into("<I", v5, 0, 4)
            v5[4:132] = d[4:132]                                  # node, withdrawer, two collectors
            struct.pack_into("<Q", v5, 144, pending + 7)          # a distinct pending amount
            a["data"] = bytes(v5); c += 1
    if not c: continue
    bank = fields(sub(inp, 6))
    bank = [(f, w, feats(v, accts) if f == 16 else v) for f, w, v in bank]
    txns = [v for f, w, v in fields(inp) if f == 1]
    new = encode([(1, 2, t) for t in txns] + [(2, 2, enc_acct(a)) for a in accts] + [(6, 2, encode(bank))])
    path = os.path.join(dst, n)
    pid = os.fork()
    if pid == 0:
        dn = os.open(os.devnull, os.O_WRONLY); os.dup2(dn, 1); os.dup2(dn, 2)
        sz = ctypes.c_ulong(len(buf))
        ok = lib.sol_compat_block_execute_v1(buf, ctypes.byref(sz), new, ctypes.c_ulong(len(new)))
        if ok and sz.value: open(path, 'wb').write(encode([(1, 2, meta), (2, 2, new), (3, 2, buf.raw[:sz.value])])); os._exit(0)
        os._exit(1)
    _, st = os.waitpid(pid, 0)
    if os.WIFEXITED(st) and os.WEXITSTATUS(st) == 0: made += 1; conv += c
print(f"{made} fixtures, {conv} vote accounts converted")
