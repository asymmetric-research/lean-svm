#!/usr/bin/env python3
"""Generate blocks whose transactions change the validators' vote accounts
before the end-of-slot fee distribution, with Firedancer as oracle.

usage: gen_voteblock.py <firedancer checkout> <block fixture dir> <out dir> <count> <seed> [[~]feature ...]

The fee distribution takes the leader's collector and commission from the
vote accounts of the epoch (bank fields 17/18) but deposits into the live
accounts. This generator makes our key the withdrawer of every V4 vote account
of the template (optionally with its epoch credits and pending delegator
rewards cleared, so that it can be closed). It then builds blocks whose
transactions:
- withdraw from vote accounts, partially, to zero (which deinitializes the
  account), or to the account itself (funded but uninitialized);
- refund them with system transfers;
- initialize them again;
- change their commission (whole percent or basis points, inflation or block
  revenue), collectors and withdrawer.
The block is built one transaction at a time and keeps only those after which
it is still valid, so that every transaction is compared.
"""
import os, struct, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode
from blockgen import greedy_main
from gen_cpi import SYSTEM, NATIVE_LOADER
from gen_block import parse_acct, enc_acct
from gen_deploy import Txn

K = b58decode
RENT = K("SysvarRent111111111111111111111111111111111")
CLOCK = K("SysvarC1ock11111111111111111111111111111111")
EPOCH_SCHEDULE = K("SysvarEpochSchedu1e111111111111111111111111")
VOTE = K("Vote111111111111111111111111111111111111111")
V4_SIZE = 3762

def credits_span(d):
    """Offset of the epoch credits vector of a V4 state, and its end."""
    o = 4 + 128 + 4 + 8
    o += 1 + (48 if d[o] else 0)                                 # BLS key
    n = struct.unpack_from("<Q", d, o)[0]; o += 8 + 13 * n       # votes
    o += 1 + (8 if d[o] else 0)                                  # root
    n = struct.unpack_from("<Q", d, o)[0]; o += 8 + 40 * n       # authorized voters
    n = struct.unpack_from("<Q", d, o)[0]
    return o, o + 8 + 24 * n

def build(rng, fix, feats):
    inp = sub(fix, 2)
    accts = [parse_acct(v) for f, w, v in fields(inp) if f == 2]
    bank = fields(sub(inp, 6))
    by = {a["key"]: a for a in accts}
    if RENT not in by or CLOCK not in by: return None
    queue = [sub(v, 1) for f, w, v in bank if f == 1]
    if not queue: return None
    last = queue[-1]
    lpby, thr = struct.unpack_from("<Qd", by[RENT]["data"], 0)
    def rent_min(n): return int((128 + n) * lpby * thr)
    key = lambda: rng.randbytes(32)
    def put(k, lamports, data=b"", owner=SYSTEM, executable=False):
        a = dict(key=k, lamports=lamports, data=data, owner=owner, executable=executable)
        if k in by: accts.remove(by[k])
        accts.append(a); by[k] = a
    if SYSTEM not in by: put(SYSTEM, 1, b"system_program", NATIVE_LOADER, True)
    if VOTE not in by: put(VOTE, 1, b"vote_program", NATIVE_LOADER, True)
    W = key(); put(W, 10**12)
    payers = [key() for _ in range(2)]
    for p in payers: put(p, 10**13)
    votes = []
    for a in list(accts):
        d = a["data"]
        if a["owner"] != VOTE or len(d) != V4_SIZE or struct.unpack_from("<I", d, 0)[0] != 3: continue
        d = bytearray(d)
        d[36:68] = W                                             # authorized withdrawer
        if rng.random() < 0.7:
            try: s, e = credits_span(bytes(d))
            except (struct.error, IndexError): continue
            tail = bytes(d[e:e + 16])                             # last timestamp
            d = d[:s] + struct.pack("<Q", 0) + tail
            d += bytes(V4_SIZE - len(d))
        if rng.random() < 0.6: struct.pack_into("<Q", d, 136, 0) # pending delegator rewards
        a["data"] = bytes(d)
        votes.append(a["key"])
    if not votes: return None
    sysacct = key(); put(sysacct, rent_min(0) + rng.choice([0, 1000]))
    sm = lambda k: (k, True, True)
    ro = lambda k: (k, False, False)
    def one(t):
        v = rng.choice(votes)
        lam = by[v]["lamports"]
        n = rng.randrange(12)
        if n == 0:   t.add(VOTE, [sm(v), sm(v), sm(W)], struct.pack("<IQ", 3, lam))           # to itself: deinit
        elif n == 1: t.add(VOTE, [sm(v), sm(rng.choice(payers)), sm(W)], struct.pack("<IQ", 3, rng.choice([lam, lam, lam - 1])))
        elif n == 2: t.add(VOTE, [sm(v), sm(sysacct), sm(W)],
                           struct.pack("<IQ", 3, rng.choice([1, max(0, lam - rent_min(V4_SIZE)), max(0, lam - rent_min(V4_SIZE) + 1)])))
        elif n == 3: t.add(SYSTEM, [sm(t.payer), sm(v)], struct.pack("<IQ", 2, rng.choice([1, rent_min(V4_SIZE), 10**10])))
        elif n == 4:
            node = rng.choice([key(), t.payer])
            t.add(VOTE, [sm(v), ro(RENT), ro(CLOCK), sm(node)],
                  struct.pack("<I", 0) + node + key() + rng.choice([W, key()]) + bytes([rng.choice([0, 5, 100])]))
        elif n == 5: t.add(VOTE, [sm(v), sm(W)], struct.pack("<IB", 5, rng.choice([0, 7, 100])))
        elif n == 6: t.add(VOTE, [sm(v), sm(W)], struct.pack("<IHI", 18, rng.choice([0, 500, 10000, 65535]), rng.choice([0, 1, 1])))
        elif n == 7:
            c = rng.choice([v, sysacct, key(), t.payer])
            t.add(VOTE, [sm(v), sm(c), sm(W)], struct.pack("<II", 17, rng.choice([0, 1, 1])))
        elif n == 8: t.add(VOTE, [sm(v), ro(CLOCK), sm(W)], struct.pack("<I", 1) + rng.choice([W, key()]) + struct.pack("<I", 1))
        elif n == 9:                                                                         # deinit and refund
            t.add(VOTE, [sm(v), sm(v), sm(W)], struct.pack("<IQ", 3, lam))
            t.add(SYSTEM, [sm(t.payer), sm(v)], struct.pack("<IQ", 2, rng.choice([1, 10**9])))
        elif n == 10:                                                                        # close and reinitialize
            t.add(VOTE, [sm(v), sm(sysacct), sm(W)], struct.pack("<IQ", 3, lam))
            t.add(SYSTEM, [sm(t.payer), sm(v)], struct.pack("<IQ", 2, rent_min(V4_SIZE)))
            t.add(VOTE, [sm(v), ro(RENT), ro(CLOCK), sm(t.payer)], struct.pack("<I", 0) + t.payer + key() + W + b"\x05")
        else: t.add(VOTE, [sm(v), sm(W)], struct.pack("<IQ", 19, rng.choice([1, 10**6])))
    txns = []
    for _ in range(14):
        t = Txn(rng.choice(payers))
        for _ in range(rng.choice([1, 1, 2])): one(t)
        txns.append(t.message(last, [key()]))
    if any(f == 16 for f, w, v in bank):
        bank = [(f, w, feats(v, accts) if f == 16 else v) for f, w, v in bank]
    rest = [(2, 2, enc_acct(x)) for x in accts] + [(6, 2, encode(bank))]
    return (lambda ts: encode([(1, 2, t) for t in ts] + rest)), txns

if __name__ == "__main__":
    greedy_main(sys.argv[1:], build, "voteblock")
