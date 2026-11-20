#!/usr/bin/env python3
"""Generate blocks of stake program transactions over shared stake accounts,
with Firedancer as oracle.

usage: gen_stakeblock.py <firedancer checkout> <block fixture dir> <out dir> <count> <seed> [[~]feature ...]

The stake program is a core BPF program on mainnet, so these blocks run its
real ELF (from templates that carry it) through the VM, sysvar and
epoch-stake syscalls, across transactions. The stake accounts start
missing, uninitialized, initialized, active, deactivating or inactive
(delegated to a vote account of the template). The stake program and its program data are copied from
the first template that has both (most carry only the program account).
The transactions:
- create, initialize (also checked), delegate, deactivate;
- withdraw partially or fully, refund an emptied account and initialize it
  again;
- split, merge, move stake and lamports, change authorities.
Templates inside a partitioned rewards period are skipped (the stake program
refuses most instructions there, and the model does not cover those slots).
The block is built one transaction at a time (see blockgen.py).
"""
import os, struct, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode
from gen_cpi import SYSTEM, NATIVE_LOADER
from gen_block import parse_acct, enc_acct
from gen_deploy import Txn
from blockgen import greedy_main

K = b58decode
RENT = K("SysvarRent111111111111111111111111111111111")
CLOCK = K("SysvarC1ock11111111111111111111111111111111")
STAKE_HISTORY = K("SysvarStakeHistory1111111111111111111111111")
EPOCH_REWARDS = K("SysvarEpochRewards1111111111111111111111111")
STAKE = K("Stake11111111111111111111111111111111111111")
STAKE_CONFIG = K("StakeConfig11111111111111111111111111111111")
VOTE = K("Vote111111111111111111111111111111111111111")
LOADER3 = K("BPFLoaderUpgradeab1e11111111111111111111111")
U64MAX = 2**64 - 1

DONOR = []      # the stake program and its program data, from the first template that has both

def accept(path):
    inp = sub(open(path, "rb").read(), 2)
    accts = {a["key"]: a for a in (parse_acct(v) for f, w, v in fields(inp) if f == 2)}
    if not DONOR and STAKE in accts and accts[STAKE]["owner"] == LOADER3:
        pd = accts[STAKE]["data"][4:36]
        if pd in accts and len(accts[pd]["data"]) > 45:
            d = bytearray(accts[pd]["data"]); struct.pack_into("<Q", d, 4, 0)   # deployed at slot 0
            DONOR.extend([dict(accts[STAKE]), dict(accts[pd], data=bytes(d))])
    er = accts.get(EPOCH_REWARDS)
    if er and len(er["data"]) > 80 and er["data"][80]: return False
    return any(a["owner"] == VOTE and len(a["data"]) == 3762 and a["data"][0] == 3 for a in accts.values())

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
    epoch = struct.unpack_from("<Q", by[CLOCK]["data"], 16)[0]
    key = lambda: rng.randbytes(32)
    def put(k, lamports, data=b"", owner=SYSTEM, executable=False):
        a = dict(key=k, lamports=lamports, data=data, owner=owner, executable=executable)
        if k in by: accts.remove(by[k])
        accts.append(a); by[k] = a
    if SYSTEM not in by: put(SYSTEM, 1, b"system_program", NATIVE_LOADER, True)
    if not DONOR: return None
    for a in DONOR: put(a["key"], a["lamports"], a["data"], a["owner"], a["executable"])
    votes = [a["key"] for a in accts if a["owner"] == VOTE and len(a["data"]) == 3762 and a["data"][0] == 3]
    if not votes: return None
    A, B = key(), key()                                          # authorities
    put(A, 10**9); put(B, 10**9)
    payers = [key() for _ in range(2)]
    for p in payers: put(p, 10**14)
    reserve = rent_min(200)
    def meta(staker, withdrawer):
        return struct.pack("<Q", reserve) + staker + withdrawer + struct.pack("<qQ", 0, 0) + bytes(32)
    def delegation(voter, amount, act, deact):
        return voter + struct.pack("<QQQd", amount, act, deact, 0.25) + struct.pack("<Q", 0)
    stakes = [key() for _ in range(3)]
    lams = {}
    for s in stakes:
        q = rng.randrange(7)
        lam = reserve + rng.choice([0, 1, 10**9, 10**12])
        auth = rng.choice([(A, A)] * 6 + [(A, B), (B, A)])
        if q == 0: continue                                      # missing
        if q == 1: d = bytes(200)                                # uninitialized
        elif q == 2: d = struct.pack("<I", 1) + meta(*auth)      # initialized
        else:
            act, deact = [(max(0, epoch - 5), U64MAX), (max(0, epoch - 5), epoch),
                          (max(0, epoch - 9), max(0, epoch - 4)), (epoch, U64MAX)][q - 3]
            amt = max(0, lam - reserve)
            d = struct.pack("<I", 2) + meta(*auth) + delegation(rng.choice(votes), amt, act, deact) + b"\0"
        d = d + bytes(200 - len(d))
        put(s, lam, d, STAKE); lams[s] = lam
    sm = lambda k: (k, True, True)
    w = lambda k: (k, True, False)
    ro = lambda k: (k, False, False)
    def amount(s):
        v = lams.get(s, reserve)
        return rng.choice([1, 10**9, v, v, max(0, v - reserve), max(0, v - reserve - 1), v - 1])
    def one(t):
        s, s2 = rng.sample(stakes, 2)
        au = rng.choice([A] * 6 + [B])
        n = rng.randrange(14)
        if n == 0: t.add(SYSTEM, [sm(t.payer), sm(s)], struct.pack("<IQQ", 0, reserve + rng.choice([0, 10**9, 10**12]), 200) + STAKE)
        elif n == 1: t.add(STAKE, [w(s), ro(RENT)], struct.pack("<I", 0) + A + rng.choice([A, B]) + struct.pack("<qQ", 0, 0) + bytes(32))
        elif n == 2: t.add(STAKE, [w(s), ro(RENT), ro(A), sm(rng.choice([A, B]))], struct.pack("<I", 9))
        elif n == 3: t.add(STAKE, [w(s), ro(rng.choice(votes)), ro(CLOCK), ro(STAKE_HISTORY), ro(STAKE_CONFIG), sm(au)], struct.pack("<I", 2))
        elif n == 4: t.add(STAKE, [w(s), ro(CLOCK), sm(au)], struct.pack("<I", 5))
        elif n == 5: t.add(STAKE, [w(s), w(rng.choice([t.payer, s2, s])), ro(CLOCK), ro(STAKE_HISTORY), sm(au)], struct.pack("<IQ", 4, amount(s)))
        elif n == 6: t.add(STAKE, [w(s), w(s2), sm(au)], struct.pack("<IQ", 3, amount(s)))
        elif n == 7: t.add(STAKE, [w(s), w(s2), ro(CLOCK), ro(STAKE_HISTORY), sm(au)], struct.pack("<I", 7))
        elif n == 8: t.add(STAKE, [w(s), ro(CLOCK), sm(au)], struct.pack("<I", 1) + rng.choice([A, B]) + struct.pack("<I", rng.choice([0, 1])))
        elif n == 9: t.add(STAKE, [w(s), w(s2), sm(au)], struct.pack("<IQ", 16, amount(s)))
        elif n == 10: t.add(STAKE, [w(s), w(s2), sm(au)], struct.pack("<IQ", 17, amount(s)))
        elif n == 11: t.add(SYSTEM, [sm(t.payer), w(s)], struct.pack("<IQ", 2, rng.choice([1, reserve, 10**9])))
        elif n == 12:                                            # empty, refund, initialize again
            t.add(STAKE, [w(s), w(t.payer), ro(CLOCK), ro(STAKE_HISTORY), sm(A)], struct.pack("<IQ", 4, lams.get(s, reserve)))
            t.add(SYSTEM, [sm(t.payer), w(s)], struct.pack("<IQ", 2, reserve + rng.choice([0, 10**9])))
            t.add(STAKE, [w(s), ro(RENT)], struct.pack("<I", 0) + B + B + struct.pack("<qQ", 0, 0) + bytes(32))
        else: t.add(SYSTEM, [w(s)], struct.pack("<I", 1) + SYSTEM)   # assign away: refused
    txns = []
    for _ in range(16):
        t = Txn(rng.choice(payers))
        for _ in range(rng.choice([1, 1, 2, 3])): one(t)
        txns.append(t.message(last, [key()]))
    if any(f == 16 for f, w_, v in bank):
        bank = [(f, w_, feats(v, accts) if f == 16 else v) for f, w_, v in bank]
    rest = [(2, 2, enc_acct(x)) for x in accts] + [(6, 2, encode(bank))]
    return (lambda ts: encode([(1, 2, t) for t in ts] + rest)), txns

if __name__ == "__main__":
    greedy_main(sys.argv[1:], build, "stakeblock", accept=accept)
