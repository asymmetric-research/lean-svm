#!/usr/bin/env python3
"""Generate vote program instruction fixtures with Firedancer as oracle.

usage: gen_vote.py <firedancer checkout> <template instr .fix> <out dir> <count> <seed> [[~]feature ...]

The public vote fixtures rarely get past the first checks of the tower
logic.  This generator builds a consistent scene: a slot hashes sysvar, a
clock, a vote account whose tower was produced by voting on slots of that
history, and an instruction that continues it (a legacy vote, a full tower
update in any of its encodings, an authorization, a withdrawal, ...).  It
then perturbs zero to two things, mostly at the boundaries the program
checks: a lockout, a root, a timestamp, a balance, an epoch, a signer.
"""
import ctypes, hashlib, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode, edit, feature_edit
from gen_cpi import acct, SYSTEM, NATIVE_LOADER, SYSVAR_OWNER
from gen_loader import find_pda, Scn

VOTE = b58decode("Vote111111111111111111111111111111111111111")
RENT = b58decode("SysvarRent111111111111111111111111111111111")
CLOCK = b58decode("SysvarC1ock11111111111111111111111111111111")
SLOT_HASHES = b58decode("SysvarS1otHashes111111111111111111111111111")
ALPENGLOW = b58decode("A1pengvuM6JEcyNuTnMqepBKhwHE3N6PmUrdATGawhJS")
V4_SZ = 3762

def cu16(n):
    out = bytearray()
    while True:
        b = n & 0x7f; n >>= 7
        if n: out.append(b | 0x80)
        else: out.append(b); return bytes(out)

def varint(n):
    out = bytearray()
    while True:
        b = n & 0x7f; n >>= 7
        if n: out.append(b | 0x80)
        else: out.append(b); return bytes(out)

BLST = None
def bls_proof(rng, vote_key):
    """A BLS public key and its proof of possession for a vote account
    (valid most of the time), made with the vendored blst if it was built
    (see scripts/gen_oracles.sh); random bytes otherwise."""
    global BLST
    path = os.path.expanduser("~/.cache/svm-lean/blst/libblst.so")
    if BLST is None: BLST = ctypes.CDLL(path) if os.path.exists(path) else False
    if not BLST or rng.random() < 0.15: return rng.randbytes(48 + 96)
    sk = ctypes.create_string_buffer(32); ikm = rng.randbytes(32)
    BLST.blst_keygen(sk, ikm, ctypes.c_size_t(32), None, ctypes.c_size_t(0))
    p1 = ctypes.create_string_buffer(144); pk = ctypes.create_string_buffer(48)
    BLST.blst_sk_to_pk_in_g1(p1, sk); BLST.blst_p1_compress(pk, p1)
    msg = b"ALPENGLOW" + (vote_key if rng.random() < 0.9 else rng.randbytes(32)) + pk.raw
    dst = b"BLS_POP_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_"
    h = ctypes.create_string_buffer(288); sig = ctypes.create_string_buffer(288); out = ctypes.create_string_buffer(96)
    BLST.blst_hash_to_g2(h, msg, ctypes.c_size_t(len(msg)), dst, ctypes.c_size_t(len(dst)), None, ctypes.c_size_t(0))
    BLST.blst_sign_pk_in_g1(sig, h, sk); BLST.blst_p2_compress(out, sig)
    return pk.raw + out.raw

def push_vote(st, slot, cur_slot):
    """Agave `process_next_vote_slot` on the scene's state."""
    votes = st["votes"]
    if votes and slot <= votes[-1][1]: return
    while votes and votes[-1][1] + (1 << min(votes[-1][2], 31)) < slot: votes.pop()
    if len(votes) == 31: st["root"] = votes.pop(0)[1]
    votes.append([min(max(cur_slot - slot, 0), 255), slot, 1])
    n = len(votes)
    for i, v in enumerate(votes):
        if n > i + v[2]: v[2] += 1

def enc_state(st, version=3):
    opt = lambda x, f: b"\0" if x is None else b"\1" + f(x)
    q = lambda x: struct.pack("<Q", x & (2**64 - 1))
    votes = b"".join((b"" if version == 1 else bytes([v[0]])) + struct.pack("<QI", v[1], v[2]) for v in st["votes"])
    tail = (struct.pack("<Q", len(st["votes"])) + votes + opt(st["root"], q)
            + struct.pack("<Q", len(st["voters"])) + b"".join(q(e) + k for e, k in st["voters"]))
    if version != 3: tail += bytes(32 * 48 + 8) + b"\1"
    tail += (struct.pack("<Q", len(st["credits"])) + b"".join(q(a) + q(b) + q(c) for a, b, c in st["credits"])
             + q(st["ts"][0]) + q(st["ts"][1]))
    if version == 3:
        head = (struct.pack("<I", 3) + st["node"] + st["withdrawer"] + st["irc"] + st["brc"]
                + struct.pack("<HHQ", st["ir_bps"], st["br_bps"], st["pending"]) + opt(st["bls"], lambda x: x))
    else:
        head = struct.pack("<I", version) + st["node"] + st["withdrawer"] + bytes([min(st["ir_bps"] // 100, 255)])
    return head + tail

def build(rng, template, feats):
    tictx = sub(template, 2)
    sysvars = {sub(v, 1): v for f, w, v in fields(tictx) if f == 3 and sub(v, 6) == SYSVAR_OWNER}
    if RENT not in sysvars: raise SystemExit("template lacks rent")
    rent = sub(sysvars[RENT], 9)
    lpby, thr = struct.unpack_from("<Qd", rent, 0)
    def rent_min(n): return int((128 + n) * lpby * thr)
    key = lambda: rng.randbytes(32)
    # The fork: slots with their hashes, newest first, possibly with gaps.
    cur = rng.choice([20, 200, 5000, 10**6, 2**40])
    n_hist = rng.choice([1, 3, 20, 40, 100, 512])
    slots = []; s = cur - 1
    while len(slots) < n_hist and s >= 0:
        slots.append(s); s -= rng.choice([1, 1, 1, 1, 2, 5])
    hist = [(x, rng.randbytes(32)) for x in slots]
    hash_of = dict(hist)
    asc = slots[::-1]
    epoch = rng.choice([0, 1, 5, 700])
    unix = rng.choice([0, 1700000000])
    clock = struct.pack("<QqQQq", cur, unix - 100, epoch, epoch + rng.choice([1, 1, 1, 0, 2]), unix)
    sh = struct.pack("<Q", len(hist)) + b"".join(struct.pack("<Q", a) + h for a, h in hist)
    # The vote account: a tower built by voting on a prefix of the history.
    node, withdrawer, voter = key(), key(), key()
    st = dict(node=node, withdrawer=withdrawer, irc=key(), brc=node, ir_bps=rng.choice([0, 500, 10000]),
              br_bps=10000, pending=rng.choice([0, 0, 0, 7]), bls=rng.choice([None, None, None, rng.randbytes(48)]),
              votes=[], root=None, voters=[(epoch, voter)], credits=[], ts=(0, 0))
    split = rng.randrange(len(asc) + 1)
    voted = [x for x in asc[:split] if rng.random() < 0.9]
    if rng.random() < 0.3:                      # votes older than the history
        old = sorted(rng.sample(range(0, max(2, asc[0])), min(rng.randrange(1, 40), max(1, asc[0] - 1))))
        voted = old + voted
    for x in voted: push_vote(st, x, x + rng.choice([1, 1, 2, 3, 20, 300]))
    if st["votes"] and rng.random() < 0.5: st["ts"] = (st["votes"][-1][1], unix - rng.choice([0, 5, 50]))
    # A tower no vote sequence produces: confirmation counts beyond the maximum.
    if st["votes"] and rng.random() < 0.04: st["votes"][rng.randrange(len(st["votes"]))][2] = rng.choice([32, 40, 2**32 - 1])
    cred_epoch = max(0, epoch - rng.choice([0, 0, 1, 2, 3]))
    if rng.random() < 0.7:
        base = rng.randrange(1000)
        st["credits"] = [(max(0, cred_epoch - 1), base, base // 2), (cred_epoch, base + rng.randrange(50), base)][-rng.choice([1, 2]):]
        if rng.random() < 0.1: st["credits"] = [(max(0, cred_epoch - 63 + i), i + 1, i) for i in range(64)]
    r = rng.random()
    if r < 0.15: st["voters"] = [(max(0, epoch - 1), voter)]
    elif r < 0.25: st["voters"] = sorted({max(0, epoch - 2): key(), max(0, epoch - 1): voter, epoch + 1: key()}.items())
    elif r < 0.3: st["voters"].append((epoch + 2, key()))
    elif r < 0.34: st["voters"] = [(epoch, key()), (epoch, voter)]            # one epoch twice: the later entry counts
    version = rng.choice([3] * 8 + [2, 1])
    data_len = V4_SZ if version != 1 else rng.choice([3731, V4_SZ])
    body = enc_state(st, version)
    if version != 3 and rng.random() < 0.05:                                   # prior voters `is_empty` flag
        i = body.rfind(bytes(32 * 48 + 8) + b"\1")
        if i >= 0: body = body[:i + 32 * 48 + 8] + bytes([rng.choice([0, 2])]) + body[i + 32 * 48 + 9:]
    vdata = body + bytes(max(0, data_len - len(body)))
    if rng.random() < 0.02: vdata = struct.pack("<I", 4) + vdata[4:951]          # the V5 discriminant at the V5 size
    vlam = rent_min(V4_SZ) + rng.choice([0, 0, 1, 10**9])
    after = [dict(st, votes=[list(v) for v in st["votes"]])]
    def proposed(extra):
        """The tower after also voting on `extra`."""
        ns = dict(st, votes=[list(v) for v in st["votes"]])
        for x in extra: push_vote(ns, x, cur)
        return ns
    newer = [x for x in asc if not st["votes"] or x > st["votes"][-1][1]]
    scn = Scn(); vk = key()
    scn.add(vk, vlam, vdata, VOTE, w=True)
    ts_opt = lambda: rng.choice([None, None, unix, unix + 1, unix - 200, st["ts"][1], -5])
    opt_i64 = lambda t: b"\0" if t is None else b"\1" + struct.pack("<q", t)
    kind = rng.choice(["vote", "vote", "update", "update", "compact", "compact", "tower", "tower", "tower",
                       "withdraw", "withdraw", "authorize", "authorize", "checked", "seed", "identity",
                       "commission", "bps", "collector", "init"])
    extra_accounts = []
    if kind == "vote":
        pick = newer[-rng.choice([1, 1, 2, 5, 40]):] if newer else asc[-2:]
        if rng.random() < 0.25: pick = asc[:2] + pick
        if rng.random() < 0.1: pick = pick[::-1]
        if st["votes"] and rng.random() < 0.15: pick = pick + [st["votes"][rng.randrange(len(st["votes"]))][1]]
        if rng.random() < 0.03: pick = pick + [cur + 7] * rng.choice([140, 154, 155])
        h = hash_of.get(max(pick), key()) if pick else key()
        if rng.random() < 0.07: h = key()
        scn.add(SLOT_HASHES, None, None, None); scn.add(CLOCK, None, None, None)
        scn.add(voter, 1, b"", SYSTEM, s=True)
        data = (struct.pack("<I", rng.choice([2, 6])) + struct.pack("<Q", len(pick))
                + b"".join(struct.pack("<Q", x) for x in pick) + h + opt_i64(ts_opt()))
        if data[:4] == b"\6\0\0\0": data += key()
    elif kind in ("update", "compact", "tower"):
        ns = proposed(newer[-rng.choice([1, 1, 3, 10, 31, 60]):] if newer else [])
        lock = [[v[1], v[2]] for v in ns["votes"]]; root = ns["root"]
        p = rng.randrange(16)
        if p == 0 and lock: lock[rng.randrange(len(lock))][1] += rng.choice([-1, 1, 30])
        elif p == 1 and lock: lock[rng.randrange(len(lock))][0] += rng.choice([-1, 1])
        elif p == 2: root = rng.choice([None, 0, (root or 0) + 1, (st["root"] or 1) - 1, lock[0][0] if lock else 3])
        elif p == 3 and lock: lock.pop(rng.randrange(len(lock)))
        elif p == 4 and len(lock) > 1: i = rng.randrange(len(lock) - 1); lock[i], lock[i + 1] = lock[i + 1], lock[i]
        elif p == 5: lock = lock + [[cur, 1]]
        elif p == 6: lock = []
        elif p == 7 and lock: lock = [[max(1, lock[0][0] - 3), lock[0][1] + 1]] + lock
        lock = [[max(0, a), max(0, min(c, 255))] for a, c in lock]
        h = hash_of.get(lock[-1][0], key()) if lock else key()
        if rng.random() < 0.07: h = key()
        ts = ts_opt()
        if kind == "update":
            sw = rng.random() < 0.3
            data = (struct.pack("<I", 9 if sw else 8) + struct.pack("<Q", len(lock))
                    + b"".join(struct.pack("<QI", a, c) for a, c in lock)
                    + (b"\0" if root is None else b"\1" + struct.pack("<Q", root)) + h + opt_i64(ts) + (key() if sw else b""))
        else:
            tag = {"compact": [12, 13], "tower": [14, 15]}[kind][rng.random() < 0.3]
            prev = root or 0; offs = b""; ok = True
            for a, c in lock:
                if a < prev: ok = False; break
                offs += varint(a - prev) + bytes([c]); prev = a
            if not ok: offs = b"".join(varint(1) + bytes([c]) for _, c in lock)
            cnt = cu16(len(lock))
            q = rng.random()
            if q < 0.03 and len(cnt) == 1: cnt = bytes([cnt[0] | 0x80, 0])          # non-minimal length
            elif q < 0.06 and lock and offs[0] < 0x80: offs = bytes([offs[0] | 0x80, 0]) + offs[1:]   # trailing zero byte
            elif q < 0.09 and lock: offs = b"\xff" * 9 + b"\x7f" + offs[1:]         # offset with bits beyond 64
            elif q < 0.11: cnt = cu16(617); offs = (varint(1) + b"\x01") * 617      # more lockouts than fit
            data = (struct.pack("<I", tag) + struct.pack("<Q", 2**64 - 1 if root is None else root)
                    + cnt + offs + h + opt_i64(ts))
            if kind == "tower": data += key()
            if tag in (13, 15): data += key()
        scn.add(voter, 1, b"", SYSTEM, s=True)
    elif kind == "withdraw":
        keep = rng.choice([0, 0, rent_min(V4_SZ), rent_min(V4_SZ) - 1, rent_min(V4_SZ) + st["pending"], vlam + 1, 5])
        amount = max(0, vlam - keep) if keep <= vlam else vlam + 1
        scn.add(key(), rng.choice([0, 1, 2**64 - 5]), b"", SYSTEM, w=True)
        scn.add(withdrawer, 1, b"", SYSTEM, s=True)
        data = struct.pack("<IQ", 3, amount)
    elif kind in ("authorize", "checked", "seed"):
        new = key()
        typ = rng.choice([0, 0, 1, 1, 2])
        tdata = struct.pack("<I", typ) + (bls_proof(rng, vk) if typ == 2 else b"")
        signer = rng.choice([withdrawer, voter] if typ != 1 else [withdrawer, withdrawer, voter])
        scn.add(CLOCK, None, None, None)
        if kind == "authorize":
            scn.add(signer, 1, b"", SYSTEM, s=True)
            data = struct.pack("<I", 1) + new + tdata
        elif kind == "checked":
            scn.add(signer, 1, b"", SYSTEM, s=True); scn.add(new, 1, b"", SYSTEM, s=True)
            data = struct.pack("<I", 7) + tdata
        else:
            base = key(); owner = key(); seed = rng.choice([b"", b"seed", b"x" * 32, b"y" * 33, b"\xff"])
            derived = hashlib.sha256(base + seed + owner).digest()
            # The derived key is the current authority.
            if signer == withdrawer: st["withdrawer"] = derived
            else: st["voters"] = [(e, derived if k == voter else k) for e, k in st["voters"]]
            body = enc_state(st, version); scn.accts[0]["data"] = body + bytes(max(0, data_len - len(body)))
            scn.add(base, 1, b"", SYSTEM, s=True)
            sd = struct.pack("<Q", len(seed)) + seed
            if rng.random() < 0.5:
                data = struct.pack("<I", 10) + tdata + owner + sd + new
            else:
                scn.add(new, 1, b"", SYSTEM, s=True)
                data = struct.pack("<I", 11) + tdata + owner + sd
    elif kind == "identity":
        scn.add(key(), 1, b"", SYSTEM, s=True); scn.add(withdrawer, 1, b"", SYSTEM, s=True)
        data = struct.pack("<I", 4)
    elif kind == "commission":
        scn.add(withdrawer, 1, b"", SYSTEM, s=True)
        data = struct.pack("<IB", 5, rng.choice([0, 5, 100, 255]))
    elif kind == "bps":
        scn.add(withdrawer, 1, b"", SYSTEM, s=True)
        data = struct.pack("<IHI", 18, rng.choice([0, 1, 10000, 65535]), rng.choice([0, 0, 1, 2]))
    elif kind == "collector":
        ck = rng.choice([key(), key(), vk])
        dl = rng.choice([0, 0, 10])
        if ck != vk: scn.add(ck, rent_min(dl) + rng.choice([0, 0, -1, 100]), bytes(dl), rng.choice([SYSTEM, SYSTEM, SYSTEM, VOTE]), w=rng.random() < 0.85)
        else: scn.ia.append([0, True, False])
        scn.add(withdrawer, 1, b"", SYSTEM, s=True)
        data = struct.pack("<II", 17, rng.choice([0, 1, 1, 2]))
    else:
        zero = rng.random() < 0.7
        if zero: scn.accts[0]["data"] = bytes(rng.choice([V4_SZ, V4_SZ, V4_SZ, 3731, 100]))
        scn.accts[0]["lamports"] = rent_min(len(scn.accts[0]["data"])) + rng.choice([0, 0, -1, 5])
        scn.add(RENT, None, None, None); scn.add(CLOCK, None, None, None)
        scn.add(node, 1, b"", SYSTEM, s=True)
        data = struct.pack("<I", 0) + node + key() + key() + bytes([rng.choice([0, 7, 100, 255])])
    # Perturb.
    real = [a for a in scn.accts if a["lamports"] is not None]
    for _ in range(rng.choice([0, 0, 0, 1, 1, 2])):
        p = rng.randrange(12)
        a = rng.choice(real); i = rng.choice(scn.ia)
        if p == 0: i[1] = not i[1]
        elif p == 1: i[2] = not i[2]
        elif p == 2: a["owner"] = rng.choice([SYSTEM, VOTE, key()])
        elif p == 3 and a["data"]: a["data"] = struct.pack("<I", rng.randrange(6)) + a["data"][4:]
        elif p == 4: a["data"] = a["data"][:rng.choice([0, 3, 4, 100, 951, 3731, 3761])]
        elif p == 5: a["lamports"] = rng.choice([0, 1, a["lamports"] // 2, rent_min(len(a["data"])), 2**64 - 1])
        elif p == 6 and len(scn.ia) > 1: scn.ia.pop()
        elif p == 7: a["key"] = key()
        elif p == 8 and len(scn.ia) > 1: scn.ia[rng.randrange(len(scn.ia))] = list(rng.choice(scn.ia))
        elif p == 9: data = data[:rng.randrange(len(data) + 1)]
        elif p == 10: data = struct.pack("<I", rng.randrange(22)) + data[4:]
        elif p == 11: data = data + rng.randbytes(rng.choice([1, 40]))
    mine = {CLOCK: acct(CLOCK, 1, clock, SYSVAR_OWNER, False), SLOT_HASHES: acct(SLOT_HASHES, 1, sh, SYSVAR_OWNER, False)}
    if rng.random() < 0.05: del mine[SLOT_HASHES]
    sysv = {k: v for k, v in sysvars.items() if k not in (CLOCK, SLOT_HASHES)}
    sysv.update(mine)
    msg = [acct(VOTE, 1, b"vote_program", NATIVE_LOADER, True)]
    remap = {}
    for n, a in enumerate(scn.accts):
        if a["lamports"] is None: continue
        remap[n] = len(msg); msg.append(acct(a["key"], max(0, a["lamports"]), a["data"], a["owner"], a["executable"]))
    extra = list(sysv.values())
    sysidx = {k: len(msg) + n for n, k in enumerate(sysv)}
    # The Alpenglow genesis certificate.  The instruction harness does not put
    # accounts in the database, so it must have no effect here.
    if rng.random() < 0.06:
        extra.append(acct(find_pda(b"carlgration", ALPENGLOW), 1, struct.pack("<Q", 5), SYSTEM, False))
    iaccts = []
    for n, w, sg in scn.ia:
        a = scn.accts[n]
        if n not in remap and a["key"] not in sysidx: continue
        idx = remap[n] if n in remap else sysidx[a["key"]]
        iaccts.append(encode([(1, 0, idx)] + ([(2, 0, 1)] if w else []) + ([(3, 0, 1)] if sg else [])))
    fset = next(v for f, w, v in fields(tictx) if f == 10)
    ictx = encode([(1, 2, VOTE)] + [(3, 2, a) for a in msg + extra] + [(4, 2, a) for a in iaccts] +
                  [(5, 2, data), (6, 0, rng.choice([400000] * 10 + [2099, 2100, 30000])), (10, 2, fset)])
    return edit(ictx, [10], feats)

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
    made = 0; ok = 0
    while made < int(count):
        inp = build(rng, template, feats)
        sz = ctypes.c_ulong(len(buf))
        if not lib.sol_compat_instr_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp))):
            continue
        out = buf.raw[:sz.value]
        if not any(f == 1 for f, w, v in fields(out)): ok += 1
        open(os.path.join(dst, f"vote_{seed}_{made:05d}.fix"), "wb").write(
            encode([(1, 2, meta), (2, 2, inp), (3, 2, out)]))
        made += 1
    print(f"{made} fixtures, {ok} successful")

if __name__ == "__main__":
    main()
