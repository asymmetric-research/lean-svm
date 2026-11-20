#!/usr/bin/env python3
"""Second blocks: check a chain of two slots against Firedancer.

usage: gen_chain.py <firedancer checkout> <block fixture dir> <post-state dir> <out dir> <seed>

Firedancer's block harness runs one block from a given state and reports
hashes, not the state it leaves.  To check the model across slots, the
model's own state after a block (`svm-test blockdump <fixtures> <post dir>`)
is turned into the fixture of a following slot: same epoch stakes and
features, the accounts and bank fields the model computed, a new block
hash, the block's transactions once more.  Firedancer then executes that
second block.  If the model's state after the first block were wrong in
any account, balance, sysvar or counter, Firedancer's bank hash for the
second block would differ from the model's.
"""
import ctypes, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub
from rebaseline import encode
from gen_cpi import acct

def read_post(b):
    pos = 0
    def u64():
        nonlocal pos
        v = struct.unpack_from("<Q", b, pos)[0]; pos += 8; return v
    def take(n):
        nonlocal pos
        v = b[pos:pos + n]; pos += n; return v
    accts = []
    for _ in range(u64()):
        key = take(32); lam = u64(); owner = take(32); ex = take(1)[0]; data = take(u64())
        accts.append(acct(key, lam, data, owner, bool(ex)))
    st = dict(accts=accts, bank_hash=take(32), lthash=take(2048), cap=u64(), sigs=u64(), lps=u64(),
              frg=[u64() for _ in range(5)])
    st["queue"] = [(take(32), u64()) for _ in range(u64())]
    return st

def build(rng, fix, st):
    inp = sub(fix, 2)
    txns = [v for f, w, v in fields(inp) if f == 1]
    bank = fields(sub(inp, 6))
    slot = next((v for f, w, v in bank if f == 4), 0)
    height = next((v for f, w, v in bank if f == 9), 0)
    new = {1: None, 2: (0, st["lps"]),
           3: (2, encode([(i + 1, 0, v) for i, v in enumerate(st["frg"])])),
           4: (0, slot + rng.choice([1, 1, 1, 2, 5])), 5: (0, slot), 6: (0, st["cap"]),
           9: (0, height + 1), 10: (2, rng.randbytes(32)), 11: (2, st["bank_hash"]),
           12: (2, st["lthash"]), 13: (0, st["sigs"])}
    out = [(f, w, v) for f, w, v in bank if f not in new]
    out += [(f, wv[0], wv[1]) for f, wv in new.items() if wv is not None]
    out += [(1, 2, encode([(1, 2, h), (2, 0, lps)])) for h, lps in st["queue"]]
    if rng.random() < 0.3: txns = []
    return encode([(1, 2, t) for t in txns] + [(2, 2, a) for a in st["accts"]] + [(6, 2, encode(out))])

def main():
    fd, src, post, dst, seed = sys.argv[1:6]
    obj = subprocess.check_output(["make", "--silent", "CC=clang", "objdir"], cwd=fd).decode().strip()
    lib = ctypes.CDLL(os.path.join(fd, obj, "lib", "libfd_exec_sol_compat.so"))
    lib.sol_compat_init(ctypes.c_int(4))
    rng = random.Random(int(seed))
    os.makedirs(dst, exist_ok=True)
    buf = ctypes.create_string_buffer(64 << 20)
    made = 0; tried = 0
    for name in sorted(os.listdir(post)):
        fix = open(os.path.join(src, name[:-len(".post")]), "rb").read()
        st = read_post(open(os.path.join(post, name), "rb").read())
        meta = next((v for f, w, v in fields(fix) if f == 1), b"")
        inp = build(rng, fix, st)
        # Named after the first block, so that the pair can be replayed as a chain.
        path = os.path.join(dst, name[:-len(".post")] + ".chain.fix")
        tried += 1
        pid = os.fork()
        if pid == 0:
            devnull = os.open(os.devnull, os.O_WRONLY); os.dup2(devnull, 1); os.dup2(devnull, 2)
            sz = ctypes.c_ulong(len(buf))
            ok = lib.sol_compat_block_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp)))
            if ok and sz.value:
                open(path, "wb").write(encode([(1, 2, meta), (2, 2, inp), (3, 2, buf.raw[:sz.value])]))
                os._exit(0)
            os._exit(1)
        _, status = os.waitpid(pid, 0)
        if os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0 and os.path.exists(path): made += 1
        elif os.path.exists(path): os.remove(path)
    print(f"{made} fixtures from {tried} post-states")

if __name__ == "__main__":
    main()
