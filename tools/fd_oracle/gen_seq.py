#!/usr/bin/env python3
"""Generate transaction fixtures of system-program instruction sequences, with
Firedancer as oracle.

usage: gen_seq.py <firedancer checkout> <template txn .fix> <out dir> <count> <seed> [[~]feature ...]

Each transaction runs 1-6 system instructions over three accounts whose
starting states are chosen to sit on rule boundaries: missing, empty,
allocated zero data, initialized or uninitialized nonces of 80 and 81 bytes,
accounts owned by vote, stake or a loader, balances at the rent minimum.
The instructions mix transfers, allocate/assign (also with seed), account
creation, and every nonce instruction, so that an account can be emptied,
deinitialized, refunded, reallocated and reassigned within one transaction.
Some transactions use the durable nonce of the first account, and some end
with an instruction that fails, which makes the rollback image visible.
Signatures are not checked by the harness, so every account signs.
"""
import ctypes, hashlib, os, random, struct, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode, feature_edit
from gen_cpi import acct, SYSTEM, NATIVE_LOADER, SYSVAR_OWNER

K = b58decode
RENT = K("SysvarRent111111111111111111111111111111111")
RECENT = K("SysvarRecentB1ockHashes11111111111111111111")
VOTE = K("Vote111111111111111111111111111111111111111")
STAKE = K("Stake11111111111111111111111111111111111111")
LOADER3 = K("BPFLoaderUpgradeab1e11111111111111111111111")

def with_seed(base, seed, owner): return hashlib.sha256(base + seed + owner).digest()

def build(rng, template, feats):
    tctx = sub(template, 2)
    tbank = fields(sub(tctx, 6))
    sysvars = [v for f, w, v in fields(tctx) if f == 2 and sub(v, 6) == SYSVAR_OWNER]
    rent = next((sub(v, 9) for v in sysvars if sub(v, 1) == RENT), None)
    if rent is None: raise SystemExit("template lacks rent")
    if not any(sub(v, 1) == RECENT for v in sysvars): raise SystemExit("template lacks recent blockhashes")
    lpby, thr = struct.unpack_from("<Qd", rent, 0)
    def rent_min(n): return int((128 + n) * lpby * thr)
    key = lambda: rng.randbytes(32)
    queue = [(key(), 5000) for _ in range(rng.choice([1, 5, 151]))]
    last = queue[-1][0]
    durable = hashlib.sha256(b"DURABLE_NONCE" + last).digest()
    payer, a, b = key(), key(), key()
    seed = b"s"
    c_owner = rng.choice([SYSTEM, SYSTEM, VOTE, key()])
    c = with_seed(a, seed, c_owner)
    owners = [SYSTEM, SYSTEM, SYSTEM, VOTE, STAKE, LOADER3, key()]
    accts = {}; lams = {}
    def put(k, lamports, data=b"", owner=SYSTEM, executable=False):
        if lamports > 0: accts[k] = acct(k, lamports, data, owner, executable); lams[k] = lamports
    put(SYSTEM, 1, b"system_program", NATIVE_LOADER, True)
    put(payer, rng.choice([10**12, 10**12, 5000 + rent_min(0)]))
    stored = {}
    def nonce_state(auth, h, init=1, ver=1): return struct.pack("<II", ver, init) + auth + h + struct.pack("<Q", 5000)
    for k in (a, b, c):
        q = rng.randrange(9)
        auth = rng.choice([a, b, payer])
        if q == 0: continue                                          # missing
        if q == 1: put(k, rng.choice([1, rent_min(0), rent_min(0) - 1, 10**10])); continue
        if q == 2: put(k, rng.choice([rent_min(80), 10**10]), bytes(rng.choice([1, 80, 81, 200])), rng.choice(owners)); continue
        if q in (3, 4, 5):                                           # initialized nonce
            h = rng.choice([durable, key(), key()]); stored[k] = h
            data = nonce_state(auth, h, 1, rng.choice([1, 1, 1, 0]))
            data += rng.choice([b"", b"", b"\x07", bytes(3)])
            put(k, rng.choice([rent_min(len(data)), rent_min(len(data)) + 1, 10**10, rent_min(len(data)) - 1]), data, rng.choice([SYSTEM] * 6 + [VOTE]))
            continue
        if q == 6:                                                   # uninitialized nonce
            put(k, rng.choice([rent_min(80), 10**10]), bytes(rng.choice([80, 81])) if rng.random() < 0.7
                else struct.pack("<II", 1, 0) + bytes(rng.choice([72, 73])))
            continue
        if q == 7:                                                   # stale data after a deinit: header zero, rest kept
            put(k, rng.choice([rent_min(80), 10**10]), bytes(8) + auth + key() + struct.pack("<Q", 5000), SYSTEM)
            continue
        put(k, rng.choice([rent_min(0), 10**10]), b"", rng.choice(owners))   # empty, foreign owner
    lam_of = lambda k: lams.get(k, 0)
    keys = [payer, a, b, c, SYSTEM, RECENT, RENT]
    ix = {k: i for i, k in enumerate(keys)}
    P, A, B, C, S, R, RT = range(7)
    def lamports(k):
        v = lam_of(keys[k]) if k < 4 else 0
        return rng.choice([0, 1, rent_min(0), rent_min(80), v, v, max(0, v - 1), max(0, v - rent_min(80)), 10**11])
    def space(): return rng.choice([0, 1, 80, 80, 81, 200, 10240, 10241])
    def owner(): return rng.choice(owners + [c_owner])
    def seedstr(): return struct.pack("<Q", 1) + seed
    acc = [A, B, C]
    def one():
        t = rng.randrange(13)
        x, y = rng.choice(acc), rng.choice(acc + [P])
        if t == 0: return (S, [rng.choice([P, A, B]), x], struct.pack("<IQQ", 0, lamports(rng.choice([P, x])), space()) + owner())
        if t == 1: return (S, [x], struct.pack("<I", 1) + owner())
        if t == 2: return (S, [y, x], struct.pack("<IQ", 2, lamports(y)))
        if t == 3: return (S, [rng.choice([P, B]), C, A], struct.pack("<I", 3) + a + seedstr() + struct.pack("<QQ", lamports(P), space()) + c_owner)
        if t == 4: return (S, [x, R, rng.choice([P, A, B])], struct.pack("<I", 4))
        if t == 5: return (S, [x, y, R, RT, rng.choice([P, A, B])], struct.pack("<IQ", 5, lamports(x)))
        if t == 6: return (S, [x, R, RT], struct.pack("<I", 6) + keys[rng.choice([P, A, B])])
        if t == 7: return (S, [x, rng.choice([P, A, B])], struct.pack("<I", 7) + keys[rng.choice([P, A, B])])
        if t == 8: return (S, [x], struct.pack("<IQ", 8, space()))
        if t == 9: return (S, [C, A], struct.pack("<I", 9) + a + seedstr() + struct.pack("<Q", space()) + c_owner)
        if t == 10: return (S, [C, A], struct.pack("<I", 10) + a + seedstr() + c_owner)
        if t == 11: return (S, [C, A, y], struct.pack("<IQ", 11, lamports(C)) + seedstr() + c_owner)
        return (S, [x], struct.pack("<I", 12))
    instrs = [one() for _ in range(rng.choice([1, 2, 3, 3, 4, 5, 6]))]
    blockhash = last
    if a in stored and rng.random() < 0.6:
        # Durable nonce transaction on A.
        blockhash = stored[a]
        instrs.insert(0, (S, [A, R, rng.choice([P, A, B])], struct.pack("<I", 4)))
    if rng.random() < 0.3: instrs.append((S, [P, B], struct.pack("<IQ", 2, 2**63)))   # fails
    msg = [(2, 2, encode([(1, 0, 4), (2, 0, 0), (3, 0, 3)]))]
    msg += [(3, 2, k) for k in keys] + [(5, 2, blockhash)]
    for prog, ia, data in instrs:
        msg.append((6, 2, encode([(1, 0, prog), (2, 2, bytes(ia)), (3, 2, data)])))
    msg.append((8, 0, rng.choice([1, 1, 0])))
    tx = encode([(1, 2, encode(msg))] + [(4, 2, rng.randbytes(64)) for _ in range(4)])
    bank = [(f, w, v) for f, w, v in tbank if f != 1]
    bank = [(f, w, feats(v) if f == 7 else v) for f, w, v in bank]
    bank += [(1, 2, encode([(1, 2, h), (2, 0, lps)])) for h, lps in queue]
    sysv = [v for v in sysvars if sub(v, 1) not in accts]
    return encode([(1, 2, tx)] + [(2, 2, v) for v in accts.values()] + [(2, 2, v) for v in sysv] + [(6, 2, encode(bank))])

def main():
    fd, tpl, dst, count, seed = sys.argv[1:6]
    names = sys.argv[6:]
    obj = subprocess.check_output(["make", "--silent", "CC=clang", "objdir"], cwd=fd).decode().strip()
    lib = ctypes.CDLL(os.path.join(fd, obj, "lib", "libfd_exec_sol_compat.so"))
    lib.sol_compat_init(ctypes.c_int(4))
    template = open(tpl, "rb").read()
    meta = next((v for f, w, v in fields(template) if f == 1), b"")
    rng = random.Random(int(seed))
    feats = feature_edit(fd, names, rng)
    os.makedirs(dst, exist_ok=True)
    buf = ctypes.create_string_buffer(64 << 20)
    made = 0; tried = 0
    # Keep every success; cap each failure class (txn error, instruction
    # error, custom code) so that sequences that run to the end dominate.
    classes = {}; cap = max(1, int(count) // 25)
    while made < int(count) and tried < 60 * int(count):
        tried += 1
        try: inp = build(rng, template, feats)
        except (ValueError, IndexError): continue
        sz = ctypes.c_ulong(len(buf))
        if not lib.sol_compat_txn_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp))) or not sz.value:
            continue
        out = buf.raw[:sz.value]
        cls = tuple(next((v for f, w, v in fields(out) if f == t), None) for t in (6, 7, 9))
        if cls != (None, None, None):
            if classes.get(cls, 0) >= cap: continue
            classes[cls] = classes.get(cls, 0) + 1
        open(os.path.join(dst, f"seq_{seed}_{made:05d}.fix"), "wb").write(
            encode([(1, 2, meta), (2, 2, inp), (3, 2, out)]))
        made += 1
    print(f"{made} fixtures from {tried} candidates")

if __name__ == "__main__":
    main()
