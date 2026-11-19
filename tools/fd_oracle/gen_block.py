#!/usr/bin/env python3
"""Vary public block fixtures and re-run them through Firedancer.

usage: gen_block.py <firedancer checkout> <block fixture dir> <out dir> <count> <seed> [[~]feature ...]

The public block fixtures leave most of the per-slot bookkeeping in one
state: the fee rate governor is fixed, sysvar accounts are present and
funded, the slot follows its parent directly, the leader's account is an
ordinary one.  This tool takes a public fixture and changes one to three of
those: the parent's signature count and the fee rate governor, sysvar
balances and contents (slot hashes, slot history, last restart slot,
recent blockhashes, clock), missing sysvar accounts, the incinerator, the
blockhash queue length, and the accounts of the possible leaders.

Firedancer aborts on states a bank cannot have, so every candidate runs in
a forked child; candidates that kill it are dropped.
"""
import ctypes, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode, feature_edit
from gen_cpi import acct, SYSTEM, SYSVAR_OWNER

K = lambda s: b58decode(s)
CLOCK = K("SysvarC1ock11111111111111111111111111111111")
RENT = K("SysvarRent111111111111111111111111111111111")
EPOCH_SCHEDULE = K("SysvarEpochSchedu1e111111111111111111111111")
EPOCH_REWARDS = K("SysvarEpochRewards1111111111111111111111111")
SLOT_HASHES = K("SysvarS1otHashes111111111111111111111111111")
SLOT_HISTORY = K("SysvarS1otHistory11111111111111111111111111")
RECENT_BLOCKHASHES = K("SysvarRecentB1ockHashes11111111111111111111")
LAST_RESTART_SLOT = K("SysvarLastRestartS1ot1111111111111111111111")
INCINERATOR = K("1nc1nerator11111111111111111111111111111111")
VOTE = K("Vote111111111111111111111111111111111111111")
COMPUTE_BUDGET = K("ComputeBudget111111111111111111111111111111")
NATIVE_LOADER = K("NativeLoader1111111111111111111111111111111")

def parse_acct(v):
    d = dict(key=None, lamports=0, data=b"", owner=bytes(32), executable=False, rest=[])
    for f, w, x in fields(v):
        if f == 1: d["key"] = x
        elif f == 2: d["lamports"] = x
        elif f == 9: d["data"] = x
        elif f == 6: d["owner"] = x
        elif f == 4: d["executable"] = bool(x)
        else: d["rest"].append((f, w, x))
    return d

def enc_acct(a):
    return acct(a["key"], max(0, a["lamports"]) & (2**64 - 1), a["data"], a["owner"], a["executable"])

def epoch_of(es, slot):
    spe, _, _, fne, fns = struct.unpack_from("<QQBQQ", es)
    if slot < fns: return (slot + 32).bit_length() - 1 - 5
    return fne + (slot - fns) // spe if spe else fne

def build(rng, fix, feats):
    inp = sub(fix, 2)
    txns = [v for f, w, v in fields(inp) if f == 1]
    accts = [parse_acct(v) for f, w, v in fields(inp) if f == 2]
    bank = fields(sub(inp, 6))
    by = {a["key"]: a for a in accts}
    if RENT not in by or EPOCH_SCHEDULE not in by or CLOCK not in by: return None
    es = by[EPOCH_SCHEDULE]["data"]
    slot = next((v for f, w, v in bank if f == 4), 0)
    parent = next((v for f, w, v in bank if f == 5), 0)
    lpby, thr = struct.unpack_from("<Qd", by[RENT]["data"], 0)
    def rent_min(n): return int((128 + n) * lpby * thr)
    def setb(field, wire, val):
        nonlocal bank
        done = False; out = []
        for f, w, v in bank:
            if f == field and not done: out.append((field, wire, val)); done = True
            elif f != field: out.append((f, w, v))
        if not done: out.append((field, wire, val))
        bank = out
    key = lambda: rng.randbytes(32)
    for _ in range(rng.choice([1, 1, 2, 3])):
        m = rng.randrange(19)
        if m == 0: setb(13, 0, rng.choice([0, 1, 1000, 20000, 2**33]))
        elif m == 1:
            t = rng.choice([0, 1, 10, 5000, 10000])
            setb(3, 2, encode([(1, 0, t), (2, 0, rng.choice([0, 1, 20000, 2**32 + 5])), (3, 0, t // 2), (4, 0, t * 10), (5, 0, 50)]))
            setb(13, 0, rng.choice([0, 1, 10000, 20000, 40000]))
        elif m == 2: setb(2, 0, rng.choice([0, 1, 2500, 4999, 5000, 5001, 50000]))
        elif m == 3:
            k = rng.choice([SLOT_HASHES, RECENT_BLOCKHASHES, SLOT_HISTORY, LAST_RESTART_SLOT, CLOCK])
            if k in by: by[k]["lamports"] = rng.choice([1, 2, max(1, rent_min(len(by[k]["data"])) - 1), 10**10])
        elif m == 4:
            k = rng.choice([SLOT_HASHES, RECENT_BLOCKHASHES, SLOT_HISTORY, LAST_RESTART_SLOT])
            if k in by: accts.remove(by.pop(k))
        elif m == 5 and SLOT_HASHES in by and len(by[SLOT_HASHES]["data"]) >= 20488:
            d = bytearray(by[SLOT_HASHES]["data"]); cnt = struct.unpack_from("<Q", d)[0]
            if rng.random() < 0.5 and 0 < cnt <= 512:
                struct.pack_into("<Q", d, 8 + 40 * rng.randrange(min(cnt, 512)), parent)
            else:
                n = rng.choice([0, 1, 511, 512])
                struct.pack_into("<Q", d, 0, n)
                for i in range(n): d[8 + 40 * i: 48 + 40 * i] = struct.pack("<Q", max(0, parent - 1 - i)) + rng.randbytes(32)
            by[SLOT_HASHES]["data"] = bytes(d)
        elif m == 6:
            d = rng.choice([struct.pack("<Q", 0), struct.pack("<Q", 5), struct.pack("<Q", slot), bytes(7), bytes(9)])
            if LAST_RESTART_SLOT in by: by[LAST_RESTART_SLOT]["data"] = d
            else:
                a = dict(key=LAST_RESTART_SLOT, lamports=1, data=d, owner=SYSVAR_OWNER, executable=False); accts.append(a); by[LAST_RESTART_SLOT] = a
        elif m == 7 and SLOT_HISTORY in by and len(by[SLOT_HISTORY]["data"]) >= 131097:
            d = bytearray(by[SLOT_HISTORY]["data"])
            q = rng.randrange(4)
            if q == 0: struct.pack_into("<Q", d, 131089, rng.choice([slot, max(0, slot - 3), max(0, slot - 2**21), slot + 5, 0]))
            elif q == 1: d[0] = 0
            elif q == 2:
                for _ in range(20): d[9 + rng.randrange(131072)] ^= 1 << rng.randrange(8)
            else: d[9 + (slot // 8) % 131072] = 0xff
            by[SLOT_HISTORY]["data"] = bytes(d)
        elif m == 8:
            a = dict(key=INCINERATOR, lamports=rng.choice([1, 12345, 10**12]), data=b"", owner=SYSTEM, executable=False)
            if INCINERATOR in by: accts.remove(by[INCINERATOR])
            accts.append(a); by[INCINERATOR] = a
        elif m == 9:
            # Accounts of the validators the leader may be drawn from.
            for f, w, v in bank:
                if f != 18: continue
                node = sub(v, 2)
                if not node or len(node) != 32: continue
                q = rng.randrange(5)
                if node in by: accts.remove(by.pop(node))
                if q == 0: continue
                a = dict(key=node, executable=False,
                         lamports=[0, 1, rent_min(0), rent_min(0) - 1, 2**64 - 100][q],
                         data=rng.choice([b"", b"", bytes(40)]), owner=rng.choice([SYSTEM, SYSTEM, SYSTEM, VOTE]))
                if a["lamports"]: accts.append(a); by[node] = a
        elif m == 10:
            n = rng.choice([1, 150, 151, 300, 301])
            q = [encode([(1, 2, key()), (2, 0, rng.choice([0, 5000]))]) for _ in range(n)]
            # Keep the newest entries: transactions refer to them.
            old = [v for f, w, v in bank if f == 1]
            q = (q + old)[-max(n, min(len(old), 301)):][-301:]
            bank = [(f, w, v) for f, w, v in bank if f != 1] + [(1, 2, e) for e in q]
        elif m == 11:
            d = bytearray(by[CLOCK]["data"])
            if len(d) >= 40:
                struct.pack_into("<q", d, 32, rng.choice([0, 1, 1700000000, -5]))
                struct.pack_into("<q", d, 8, rng.choice([0, 1600000000]))
                by[CLOCK]["data"] = bytes(d)
        elif m == 12 and len(es) >= 33:
            p2 = slot - rng.choice([2, 3, 9])
            if p2 >= 0 and epoch_of(es, p2) == epoch_of(es, slot): setb(5, 0, p2)
        elif m == 13 and RECENT_BLOCKHASHES in by:
            by[RECENT_BLOCKHASHES]["data"] = rng.choice([bytes(6008), by[RECENT_BLOCKHASHES]["data"][:rng.choice([8, 48, 6007])]])
        elif m == 14: setb(6, 0, rng.choice([0, 1, 2**63, 2**64 - 1]))
        elif m == 15 and txns:
            # A priority fee: append the compute budget program as a read-only
            # key and an instruction setting the price (signatures are not
            # verified by the harness).
            i = rng.randrange(len(txns)); tx = fields(txns[i])
            msg = fields(next(v for f, w, v in tx if f == 1))
            hdr = dict((f, v) for f, w, v in fields(next((v for f, w, v in msg if f == 2), b"")))
            nkeys = sum(1 for f, w, v in msg if f == 3)
            hdr[3] = hdr.get(3, 0) + 1
            ix = encode([(1, 0, nkeys), (3, 2, b"\x03" + struct.pack("<Q", rng.choice([1, 1000, 10**6, 10**9])))])
            out = []; done = False
            for f, w, v in msg:
                if f == 2: out.append((2, 2, encode([(k, 0, x) for k, x in sorted(hdr.items())])))
                elif f == 5 and not done: out.append((3, 2, COMPUTE_BUDGET)); out.append((f, w, v)); done = True
                else: out.append((f, w, v))
            out.append((6, 2, ix))
            # Keys must stay together and precede the blockhash in field order.
            keys = [x for x in out if x[0] == 3]; rest = [x for x in out if x[0] != 3]
            pos = next(k for k, x in enumerate(rest) if x[0] > 3)
            msg2 = rest[:pos] + keys + rest[pos:]
            txns[i] = encode([(f, w, encode(msg2) if f == 1 else v) for f, w, v in tx])
            if COMPUTE_BUDGET not in by:
                a = dict(key=COMPUTE_BUDGET, lamports=1, data=b"compute_budget_program", owner=NATIVE_LOADER, executable=True)
                accts.append(a); by[COMPUTE_BUDGET] = a
        elif m >= 17:
            # Other stakes behind the leader schedule: several validators,
            # equal stakes (ties are broken by vote address), zero stakes
            # (not eligible), their own collectors.
            n = rng.choice([2, 3, 3, 6, 20])
            base = rng.choice([1, 1000, 10**15])
            vals = []
            for _ in range(n):
                vote, node = key(), key()
                stake = rng.choice([0, base, base, base * 2, base * rng.randrange(1, 50)])
                v4 = rng.random() < 0.6
                fs = [(1, 2, vote), (2, 2, node), (3, 0, stake), (4, 0, rng.choice([0, 500, 10000])), (6, 0, 2 if v4 else rng.choice([0, 1]))]
                coll = rng.choice([node, vote, key(), key(), INCINERATOR, COMPUTE_BUDGET, SLOT_HASHES])
                if v4: fs += [(8, 2, coll), (9, 0, rng.choice([0, 5000, 10000, 20000]))]
                vals.append(encode(fs))
                for k in {node, coll} - {vote}:
                    if rng.random() < 0.85 and k not in by:
                        a = dict(key=k, lamports=rng.choice([rent_min(0), 10**9, 1]), data=b"", owner=SYSTEM, executable=False)
                        accts.append(a); by[k] = a
            if all(next((x for f, w, x in fields(v) if f == 3), 0) == 0 for v in vals): continue
            bank = [(f, w, v) for f, w, v in bank if f != 18] + [(18, 2, v) for v in vals]
        elif m == 16 and len(es) >= 33:
            # Only the clock's leader schedule epoch depends on this offset.
            d = bytearray(es); struct.pack_into("<Q", d, 8, rng.choice([0, 1, struct.unpack_from("<Q", d, 0)[0] * 2, 2**63]))
            by[EPOCH_SCHEDULE]["data"] = bytes(d)
    if any(f == 16 for f, w, v in bank):
        bank = [(f, w, feats(v, accts) if f == 16 else v) for f, w, v in bank]
    return encode([(1, 2, t) for t in txns] + [(2, 2, enc_acct(a)) for a in accts] + [(6, 2, encode(bank))])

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
        try: inp = build(rng, fix, feats)
        except ValueError: continue
        if inp is None: continue
        path = os.path.join(dst, f"block_{seed}_{made:05d}.fix")
        pid = os.fork()
        if pid == 0:
            # Firedancer's diagnostics for rejected candidates are not interesting.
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
    print(f"{made} fixtures from {tried} candidates")

if __name__ == "__main__":
    main()
