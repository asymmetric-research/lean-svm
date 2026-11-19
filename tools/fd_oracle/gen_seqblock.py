#!/usr/bin/env python3
"""Generate blocks of system-program transactions over shared accounts, with
Firedancer as oracle.

usage: gen_seqblock.py <firedancer checkout> <block fixture dir> <out dir> <count> <seed> [[~]feature ...]

gen_seq.py checks instruction sequences inside one transaction; this
generator spreads them over two to eight transactions of one block, so that
a later transaction sees what an earlier one committed. The cases covered:
- an account emptied, deinitialized or reassigned, and then refunded,
  recreated or reallocated;
- a nonce advanced and then used as a durable nonce again;
- a nonce rolled back by a failing transaction (fee charged, advance kept);
- a nonce withdrawn to zero, and the same address reinitialized.
The accounts start in the same boundary states as in gen_seq.py.

A public block fixture supplies the bank; its transactions are dropped.
"""
import ctypes, hashlib, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode, feature_edit
from gen_cpi import SYSTEM, NATIVE_LOADER
from gen_block import parse_acct, enc_acct
from gen_deploy import Txn

K = b58decode
RENT = K("SysvarRent111111111111111111111111111111111")
RECENT = K("SysvarRecentB1ockHashes11111111111111111111")
VOTE = K("Vote111111111111111111111111111111111111111")
STAKE = K("Stake11111111111111111111111111111111111111")
LOADER3 = K("BPFLoaderUpgradeab1e11111111111111111111111")

NONCE_BIAS = float(os.environ.get("NONCE_BIAS", "0"))

def build(rng, fix, feats):
    inp = sub(fix, 2)
    accts = [parse_acct(v) for f, w, v in fields(inp) if f == 2]
    bank = fields(sub(inp, 6))
    by = {a["key"]: a for a in accts}
    if RENT not in by or RECENT not in by: return None
    queue = [sub(v, 1) for f, w, v in bank if f == 1]
    if not queue: return None
    last = queue[-1]
    durable = hashlib.sha256(b"DURABLE_NONCE" + last).digest()
    lpby, thr = struct.unpack_from("<Qd", by[RENT]["data"], 0)
    def rent_min(n): return int((128 + n) * lpby * thr)
    key = lambda: rng.randbytes(32)
    def put(k, lamports, data=b"", owner=SYSTEM, executable=False):
        if lamports <= 0: return
        a = dict(key=k, lamports=lamports, data=data, owner=owner, executable=executable)
        if k in by: accts.remove(by[k])
        accts.append(a); by[k] = a
    if SYSTEM not in by: put(SYSTEM, 1, b"system_program", NATIVE_LOADER, True)
    payers = [key() for _ in range(3)]
    for p in payers: put(p, rng.choice([10**12, 10**12, 10**12, 5000 + rent_min(0)]))
    a, b = key(), key()
    seed = b"s"
    c_owner = rng.choice([SYSTEM, SYSTEM, VOTE, key()])
    c = hashlib.sha256(a + seed + c_owner).digest()
    owners = [SYSTEM, SYSTEM, SYSTEM, VOTE, STAKE, LOADER3, key()]
    stored = {}
    def nonce_state(auth, h, init=1, ver=1): return struct.pack("<II", ver, init) + auth + h + struct.pack("<Q", 5000)
    lams = {}
    for k in (a, b, c):
        q = rng.randrange(9)
        if k == a and rng.random() < NONCE_BIAS: q = 3
        auth = rng.choice([a, b] + payers)
        if q == 0: continue
        if q == 1: lams[k] = rng.choice([1, rent_min(0), rent_min(0) - 1, 10**10]); put(k, lams[k]); continue
        if q == 2:
            lams[k] = rng.choice([rent_min(80), 10**10])
            put(k, lams[k], bytes(rng.choice([1, 80, 81, 200])), rng.choice(owners)); continue
        if q in (3, 4, 5):
            h = rng.choice([durable, key(), key()]); stored[k] = h
            data = nonce_state(auth, h, 1, rng.choice([1, 1, 1, 0])) + rng.choice([b"", b"", b"\x07", bytes(3)])
            lams[k] = rng.choice([rent_min(len(data)), rent_min(len(data)) + 1, 10**10, rent_min(len(data)) - 1])
            put(k, lams[k], data, rng.choice([SYSTEM] * 6 + [VOTE])); continue
        if q == 6:
            lams[k] = rng.choice([rent_min(80), 10**10])
            put(k, lams[k], bytes(rng.choice([80, 81])) if rng.random() < 0.7
                else struct.pack("<II", 1, 0) + bytes(rng.choice([72, 73]))); continue
        if q == 7:
            lams[k] = rng.choice([rent_min(80), 10**10])
            put(k, lams[k], bytes(8) + auth + key() + struct.pack("<Q", 5000)); continue
        lams[k] = rng.choice([rent_min(0), 10**10]); put(k, lams[k], b"", rng.choice(owners))
    W = lambda k: (k, True, True)
    def lamports(k):
        v = lams.get(k, 10**12 if k in payers else 0)
        return rng.choice([0, 1, rent_min(0), rent_min(80), v, v, max(0, v - 1), max(0, v - rent_min(80)), 10**11])
    def space(): return rng.choice([0, 1, 80, 80, 81, 200, 10240, 10241])
    def owner(): return rng.choice(owners + [c_owner])
    seedstr = struct.pack("<Q", 1) + seed
    acc = [a, b, c]
    def one(t):
        p = t.payer
        x, y = rng.choice(acc), rng.choice(acc + [p])
        sig = rng.choice([p, a, b])
        n = rng.randrange(13)
        if n == 0: t.add(SYSTEM, [W(rng.choice([p, a, b])), W(x)], struct.pack("<IQQ", 0, lamports(p), space()) + owner())
        elif n == 1: t.add(SYSTEM, [W(x)], struct.pack("<I", 1) + owner())
        elif n == 2: t.add(SYSTEM, [W(y), W(x)], struct.pack("<IQ", 2, lamports(y)))
        elif n == 3: t.add(SYSTEM, [W(rng.choice([p, b])), W(c), W(a)],
                           struct.pack("<I", 3) + a + seedstr + struct.pack("<QQ", lamports(p), space()) + c_owner)
        elif n == 4: t.add(SYSTEM, [W(x), (RECENT, False, False), W(sig)], struct.pack("<I", 4))
        elif n == 5: t.add(SYSTEM, [W(x), W(y), (RECENT, False, False), (RENT, False, False), W(sig)],
                           struct.pack("<IQ", 5, lamports(x)))
        elif n == 6: t.add(SYSTEM, [W(x), (RECENT, False, False), (RENT, False, False)], struct.pack("<I", 6) + rng.choice([p, a, b]))
        elif n == 7: t.add(SYSTEM, [W(x), W(sig)], struct.pack("<I", 7) + rng.choice([p, a, b]))
        elif n == 8: t.add(SYSTEM, [W(x)], struct.pack("<IQ", 8, space()))
        elif n == 9: t.add(SYSTEM, [W(c), W(a)], struct.pack("<I", 9) + a + seedstr + struct.pack("<Q", space()) + c_owner)
        elif n == 10: t.add(SYSTEM, [W(c), W(a)], struct.pack("<I", 10) + a + seedstr + c_owner)
        elif n == 11: t.add(SYSTEM, [W(c), W(a), W(y)], struct.pack("<IQ", 11, lamports(c)) + seedstr + c_owner)
        else: t.add(SYSTEM, [W(x)], struct.pack("<I", 12))
    txns = []; kinds = []
    for _ in range(14):
        t = Txn(rng.choice(payers))
        bh = last
        r = rng.random()
        if r < 0.35 and a in stored:
            # Durable nonce on A, with the hash it held at the start of the
            # block (stale once an earlier transaction advanced it) or the
            # one an advance in this block writes.
            bh = rng.choice([stored[a], stored[a], durable])
            t.add(SYSTEM, [W(a), (RECENT, False, False), W(rng.choice([t.payer, a, b]))], struct.pack("<I", 4))
            kinds.append("nonce")
        else:
            kinds.append("plain")
        for _ in range(rng.choice([1, 1, 2, 3])): one(t)
        if rng.random() < 0.2:
            t.add(SYSTEM, [W(t.payer), W(b)], struct.pack("<IQ", 2, 2**63)); kinds[-1] += "+fail"
        txns.append(t.message(bh, [key()]))
    if any(f == 16 for f, w, v in bank):
        bank = [(f, w, feats(v, accts) if f == 16 else v) for f, w, v in bank]
    rest = [(2, 2, enc_acct(x)) for x in accts] + [(6, 2, encode(bank))]
    return (lambda ts: encode([(1, 2, t) for t in ts] + rest)), txns, kinds

def main():
    fd, src, dst, count, seed = sys.argv[1:6]
    names = sys.argv[6:]
    obj = subprocess.check_output(["make", "--silent", "CC=clang", "objdir"], cwd=fd).decode().strip()
    lib = ctypes.CDLL(os.path.join(fd, obj, "lib", "libfd_exec_sol_compat.so"))
    lib.sol_compat_init(ctypes.c_int(4))
    rng = random.Random(int(seed))
    feats = feature_edit(fd, names, rng)
    files = sorted(os.listdir(src))
    os.makedirs(dst, exist_ok=True)
    buf = ctypes.create_string_buffer(64 << 20)
    made = 0; tried = 0
    while made < int(count) and tried < 20 * int(count):
        tried += 1
        fix = open(os.path.join(src, rng.choice(files)), "rb").read()
        meta = next((v for f, w, v in fields(fix) if f == 1), b"")
        try: res = build(rng, fix, feats)
        except (ValueError, IndexError, struct.error): continue
        if res is None: continue
        enc, cand, ckinds = res
        def run(inp):
            r, w = os.pipe(); pid = os.fork()
            if pid == 0:
                os.close(r); devnull = os.open(os.devnull, os.O_WRONLY); os.dup2(devnull, 1); os.dup2(devnull, 2)
                sz = ctypes.c_ulong(len(buf))
                ok = lib.sol_compat_block_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp)))
                os.write(w, buf.raw[:sz.value] if ok else b""); os._exit(0)
            os.close(w); out = b""
            while True:
                c = os.read(r, 1 << 20)
                if not c: break
                out += c
            os.waitpid(pid, 0)
            return out
        # Add transactions one at a time, keeping those after which the
        # block is still valid (a rejected transaction invalidates the block
        # and hides every later one).
        keep = []; kinds = []; out = b""
        for t, k in zip(cand, ckinds):
            o = run(enc(keep + [t]))
            if o and not next((v for f, w, v in fields(o) if f == 1), 0):
                keep.append(t); kinds.append(k); out = o
            if len(keep) == 8: break
        if len(keep) < 2: continue
        path = os.path.join(dst, f"seqblock_{seed}_{made:05d}.fix")
        open(path, "wb").write(encode([(1, 2, meta), (2, 2, enc(keep)), (3, 2, out)]))
        open(path[:-4] + ".kinds", "w").write("\n".join(kinds) + "\n")
        made += 1
    print(f"{made} fixtures from {tried} candidates")

if __name__ == "__main__":
    main()
