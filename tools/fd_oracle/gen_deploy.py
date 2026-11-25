#!/usr/bin/env python3
"""Generate blocks that change programs and run them, with Firedancer as oracle.

usage: gen_deploy.py <firedancer checkout> <block fixture dir> <out dir> <count> <seed> [[~]feature ...]

Replay found a block in which a program was redeployed and a later
transaction of the same block invoked it; the model ran the old code.  No
fixture had that shape.  This generator builds blocks of two to ten
transactions over a few upgradeable programs, mixing what changes a
program (upgrade, extend, close, set authority, deploy, writes to a
buffer, lamports sent to the program data account) with invocations of
the same programs, in the same or in later transactions, directly or with
the program data account named, under a loaded-data limit or not.  Each
version of a program writes its own byte into an account it owns, so the
bank hash shows which code ran.

A public block fixture supplies the bank (slot, features, sysvars,
blockhash queue, validators); its transactions are dropped.
"""
import ctypes, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode
from gen_cpi import acct, SYSTEM, NATIVE_LOADER
from gen_prog import Asm, elf
from gen_loader import find_pda, st_buffer, st_program, st_programdata
from gen_block import parse_acct, enc_acct
from rebaseline import feature_edit

K = b58decode
LOADER = K("BPFLoaderUpgradeab1e11111111111111111111111")
RENT = K("SysvarRent111111111111111111111111111111111")
CLOCK = K("SysvarC1ock11111111111111111111111111111111")
EPOCH_SCHEDULE = K("SysvarEpochSchedu1e111111111111111111111111")
COMPUTE_BUDGET = K("ComputeBudget111111111111111111111111111111")

def version_elf(v, fail=False, pad=0):
    """A program that writes byte `v` at the start of its first account's
    data (offset 96 of the aligned input) and returns 0, or 1 if `fail`."""
    a = Asm()
    a.ins(0x72, 1, 0, 96, v)              # stb [r1+96], v
    for _ in range(pad): a.mov(2, v)
    # An ELF without relocations does not parse: return empty data.
    a.mov(1, 0); a.mov(2, 0); a.call("sol_set_return_data")
    a.mov(0, 1 if fail else 0); a.exit()
    return elf(a)

class Txn:
    """Instructions over named accounts; keys are ordered as a message wants."""
    def __init__(self, payer): self.payer = payer; self.ix = []
    def add(self, prog, metas, data): self.ix.append((prog, metas, data))
    def message(self, blockhash, extra_ro):
        flags = {self.payer: [True, True]}
        order = [self.payer]
        def note(k, w, s):
            if k not in flags: flags[k] = [False, False]; order.append(k)
            flags[k][0] |= w; flags[k][1] |= s
        for prog, metas, _ in self.ix:
            for k, w, s in metas: note(k, w, s)
            note(prog, False, False)
        for k in extra_ro: note(k, False, False)
        grp = lambda k: (0 if flags[k][1] and flags[k][0] else 1 if flags[k][1] else 2 if flags[k][0] else 3)
        keys = sorted(order, key=lambda k: (grp(k), order.index(k)))
        nsig = sum(1 for k in keys if flags[k][1])
        ro_signed = sum(1 for k in keys if grp(k) == 1)
        ro_unsigned = sum(1 for k in keys if grp(k) == 3)
        msg = [(2, 2, encode([(1, 0, nsig), (2, 0, ro_signed), (3, 0, ro_unsigned)]))]
        msg += [(3, 2, k) for k in keys] + [(5, 2, blockhash)]
        for prog, metas, data in self.ix:
            ia = bytes(keys.index(k) for k, _, _ in metas)
            msg.append((6, 2, encode([(1, 0, keys.index(prog)), (2, 2, ia), (3, 2, data)])))
        msg.append((8, 0, 1))
        return encode([(1, 2, encode(msg))] + [(4, 2, os.urandom(64)) for _ in range(nsig)])

def build(rng, fix, feats):
    inp = sub(fix, 2)
    accts = [parse_acct(v) for f, w, v in fields(inp) if f == 2]
    bank = fields(sub(inp, 6))
    by = {a["key"]: a for a in accts}
    if RENT not in by or CLOCK not in by or EPOCH_SCHEDULE not in by: return None
    queue = [sub(v, 1) for f, w, v in bank if f == 1]
    if not queue: return None

    blockhash = queue[-1]
    slot = next((v for f, w, v in bank if f == 4), 0)
    lpby, thr = struct.unpack_from("<Qd", by[RENT]["data"], 0)
    def rent_min(n): return int((128 + n) * lpby * thr)
    key = lambda: rng.randbytes(32)
    def put(k, lamports, data=b"", owner=SYSTEM, executable=False):
        a = dict(key=k, lamports=lamports, data=data, owner=owner, executable=executable)
        if k in by: accts.remove(by[k])
        accts.append(a); by[k] = a
    for k, name in [(SYSTEM, b"system_program"), (LOADER, b"bpf_loader_upgradeable"),
                    (COMPUTE_BUDGET, b"compute_budget_program")]:
        if k not in by: put(k, 1, name, NATIVE_LOADER, True)
    payers = [key() for _ in range(3)]
    for p in payers: put(p, 10**13)
    auth = payers[0] if rng.random() < 0.5 else key()
    if auth not in by: put(auth, 10**9)
    # Programs deployed before this slot (or, rarely, in it), each with an
    # account it owns and buffers holding other versions.
    progs = []
    nv = 1
    for i in range(rng.choice([1, 1, 2])):
        x, pd, d = key(), key(), key()
        code = version_elf(nv); nv += 1
        pslot = rng.choice([slot - 1, slot - 1, max(0, slot - 1000), slot]) if slot else 0
        # Room for larger versions, or exactly the code (an upgrade then needs an extend).
        room = rng.choice([0, 400, 400, 4000])
        put(pd, rent_min(45 + len(code) + room) + rng.choice([0, 0, 10**6]),
            st_programdata(pslot, auth) + code + bytes(room), LOADER)
        put(x, rent_min(36), st_program(pd), LOADER, True)
        put(d, rent_min(8), bytes(8), x)
        bufs = []
        for _ in range(rng.choice([1, 2, 2, 3])):
            b = key()
            r = rng.random()
            code2 = version_elf(nv, fail=r < 0.15, pad=rng.choice([0, 0, 0, 40]))
            if r > 0.93: code2 = bytes(code2[:200])                      # does not load
            nv += 1
            put(b, rent_min(37 + len(code2)), st_buffer(auth) + code2, LOADER)
            bufs.append(b)
        progs.append(dict(x=x, pd=pd, d=d, bufs=bufs))
    # A program deployed in this block.
    z = key(); zpd = find_pda(z, LOADER); zd = key()
    zcode = version_elf(nv); nv += 1
    zb = key()
    put(z, rent_min(36), bytes(36), LOADER)
    put(zb, rent_min(37 + len(zcode)), st_buffer(auth) + zcode, LOADER)
    put(zd, rent_min(8), bytes(8), z)
    spill = key()

    def invoke(t, p, declare_pd=False):
        x, d = (p["x"], p["d"]) if p != "z" else (z, zd)
        metas = [(d, True, False)]
        if declare_pd: metas.append((p["pd"] if p != "z" else zpd, False, False))
        t.add(x, metas, b"")
    def limit(t, n): t.add(COMPUTE_BUDGET, [], b"\x04" + struct.pack("<I", n))
    def upgrade(t, p):
        b = rng.choice(p["bufs"])
        t.add(LOADER, [(p["pd"], True, False), (p["x"], True, False), (b, True, False), (spill, True, False),
                       (RENT, False, False), (CLOCK, False, False), (auth, False, True)], struct.pack("<I", 3))
    def extend(t, p):
        n = rng.choice([1, 8, 1024, 10240])
        if rng.random() < 0.5:
            t.add(LOADER, [(p["pd"], True, False), (p["x"], True, False), (SYSTEM, False, False),
                           (t.payer, True, True)], struct.pack("<II", 6, n))
        else:
            t.add(LOADER, [(p["pd"], True, False), (p["x"], True, False), (auth, False, True), (SYSTEM, False, False),
                           (t.payer, True, True)], struct.pack("<II", 9, n))
    def close(t, p):
        t.add(LOADER, [(p["pd"], True, False), (spill, True, False), (auth, False, True), (p["x"], True, False)],
              struct.pack("<I", 5))
    def setauth(t, p):
        t.add(LOADER, [(p["pd"], True, False), (auth, False, True), (key(), False, False)], struct.pack("<I", 4))
    def deploy(t):
        t.add(LOADER, [(t.payer, True, True), (zpd, True, False), (z, True, False), (zb, True, False),
                       (RENT, False, False), (CLOCK, False, False), (SYSTEM, False, False), (auth, False, True)],
              struct.pack("<IQ", 2, len(zcode) + rng.choice([0, 100])))
    def write(t, p):
        b = rng.choice(p["bufs"])
        payload = rng.randbytes(rng.choice([1, 8]))
        t.add(LOADER, [(b, True, False), (auth, False, True)],
              struct.pack("<IIQ", 1, rng.choice([0, 40, 64]), len(payload)) + payload)
    def fund_pd(t, p):
        t.add(SYSTEM, [(t.payer, True, True), (p["pd"], True, False)], struct.pack("<IQ", 2, rng.choice([1, 10**6])))

    txns = []; kinds = []
    for _ in range(rng.randint(2, 10)):
        t = Txn(rng.choice(payers))
        p = rng.choice(progs)
        k = rng.choice(["invoke"] * 8 + ["upgrade"] * 4 + ["upgrade_invoke"] * 2 + ["extend", "extend",
                        "setauth", "deploy", "deploy", "invoke_z", "invoke_z", "invoke_z", "write", "fund", "limit"]
                       + (["close"] if rng.random() < 0.3 else []))
        if k == "invoke": invoke(t, p, rng.random() < 0.3)
        elif k == "upgrade": upgrade(t, p)
        elif k == "upgrade_invoke": upgrade(t, p); invoke(t, p, rng.random() < 0.5)
        elif k == "extend": extend(t, p)
        elif k == "close": close(t, p)
        elif k == "setauth": setauth(t, p)
        elif k == "deploy": deploy(t)
        elif k == "invoke_z": invoke(t, "z", rng.random() < 0.3)
        elif k == "write": write(t, p)
        elif k == "fund": fund_pd(t, p)
        else:
            pdlen = len(by[p["pd"]]["data"])
            limit(t, rng.choice([pdlen, pdlen + 64, pdlen + 300, pdlen + 2000, 2000, 64 * 1024 * 1024]))
            invoke(t, p, rng.random() < 0.3)
        kinds.append(f"{k} prog{progs.index(p)} slot{slot} pslot{struct.unpack_from('<Q', by[p['pd']]['data'], 4)[0]}")
        # A key no instruction uses keeps every message distinct.
        txns.append(t.message(blockhash, [key()]))
    if any(f == 16 for f, w, v in bank):
        bank = [(f, w, feats(v, accts) if f == 16 else v) for f, w, v in bank]
    return encode([(1, 2, t) for t in txns] + [(2, 2, enc_acct(a)) for a in accts] + [(6, 2, encode(bank))]), kinds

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
    made = 0; tried = 0; errs = 0
    while made < int(count) and tried < 20 * int(count):
        tried += 1
        fix = open(os.path.join(src, rng.choice(files)), "rb").read()
        meta = next((v for f, w, v in fields(fix) if f == 1), b"")
        try: res = build(rng, fix, feats)
        except (ValueError, IndexError, struct.error): continue
        if res is None: continue
        inp, kinds = res
        path = os.path.join(dst, f"deploy_{seed}_{made:05d}.fix")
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
        if os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0 and os.path.exists(path):
            open(path[:-4] + ".kinds", "w").write("\n".join(kinds) + "\n")
            made += 1
            if next((v for f, w, v in fields(sub(open(path, "rb").read(), 3)) if f == 1), 0): errs += 1
        elif os.path.exists(path): os.remove(path)
    print(f"{made} fixtures from {tried} candidates ({errs} with an invalid block)")

if __name__ == "__main__":
    main()
