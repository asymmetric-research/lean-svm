#!/usr/bin/env python3
"""Generate upgradeable-loader instruction fixtures with Firedancer as oracle.

usage: gen_loader.py <firedancer checkout> <template instr .fix> <out dir> <count> <seed> [[~]feature ...]

The public bpf-loader-v3 fixtures mostly fail before any state check.  This
generator sets up each management instruction so that it would succeed
(buffer, program and program-data accounts in the right states, a loadable
ELF, the derived program-data address, authorities that sign, enough
lamports), then perturbs zero to two things: a flag, an owner, a state, a
size, a balance, an authority, the deployment slot, the ELF.
"""
import ctypes, hashlib, json, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode, edit, feature_edit
from gen_cpi import acct, SYSTEM, NATIVE_LOADER, SYSVAR_OWNER
from gen_prog import Asm, elf

LOADER = b58decode("BPFLoaderUpgradeab1e11111111111111111111111")
RENT = b58decode("SysvarRent111111111111111111111111111111111")
CLOCK = b58decode("SysvarC1ock11111111111111111111111111111111")
P = 2**255 - 19
D = -121665 * pow(121666, -1, P) % P

def on_curve(b):
    y = int.from_bytes(b, "little") & ((1 << 255) - 1)
    if y >= P: return False
    u = (y * y - 1) % P; v = (D * y * y + 1) % P
    x2 = u * pow(v, -1, P) % P
    return x2 == 0 or pow(x2, (P - 1) // 2, P) == 1

def find_pda(seed, program):
    for bump in range(255, 0, -1):
        h = hashlib.sha256(seed + bytes([bump]) + program + b"ProgramDerivedAddress").digest()
        if not on_curve(h): return h
    return None

def st_buffer(auth): return struct.pack("<I", 1) + (b"\1" + auth if auth else b"\0")
def st_program(pd): return struct.pack("<I", 2) + pd
def st_programdata(slot, auth): return struct.pack("<IQ", 3, slot) + (b"\1" + auth if auth else b"\0")

def make_elf(rng):
    r = rng.random()
    if r < 0.08: return rng.randbytes(rng.choice([1, 64, 300]))
    a = Asm()
    for _ in range(rng.randint(0, 5)): a.mov(rng.randrange(10), rng.randrange(1 << 20))
    if rng.random() < 0.3: a.mov(1, 0); a.mov(2, 0); a.call("sol_set_return_data")
    a.mov(0, 0); a.exit()
    e = bytearray(elf(a))
    if r < 0.14: e[rng.randrange(len(e))] ^= 1 << rng.randrange(8)
    return bytes(e)

class Scn:
    def __init__(self): self.accts = []; self.ia = []
    def add(self, key, lamports, data, owner, w=False, s=False, executable=False):
        self.accts.append(dict(key=key, lamports=lamports, data=data, owner=owner, executable=executable))
        self.ia.append([len(self.accts) - 1, w, s])
        return len(self.accts) - 1

def build(rng, template, feats):
    tictx = sub(template, 2)
    sysvars = {sub(v, 1): v for f, w, v in fields(tictx) if f == 3 and sub(v, 6) == SYSVAR_OWNER}
    if RENT not in sysvars or CLOCK not in sysvars: raise SystemExit("template lacks rent / clock")
    rent = sub(sysvars[RENT], 9); clock = sub(sysvars[CLOCK], 9)
    lpby, thr = struct.unpack_from("<Qd", rent, 0)
    slot = struct.unpack_from("<Q", clock, 0)[0]
    def rent_min(n): return int((128 + n) * lpby * thr)
    key = lambda: rng.randbytes(32)
    auth = key(); s = Scn()
    kind = rng.choice(["init", "write", "deploy", "deploy", "upgrade", "upgrade", "setauth", "setauthc",
                       "close_uninit", "close_buffer", "close_pd", "extend", "extend"])
    code = make_elf(rng)
    old_slot = slot - 1 if slot > 0 else 0
    if kind == "init":
        s.add(key(), rent_min(100), bytes(rng.choice([4, 37, 100])), LOADER, w=True)
        s.add(auth, 1, b"", SYSTEM)
        data = struct.pack("<I", 0)
    elif kind == "write":
        n = rng.choice([37, 60, 200])
        s.add(key(), rent_min(n), st_buffer(auth) + bytes(n - 37), LOADER, w=True)
        s.add(auth, 1, b"", SYSTEM, s=True)
        payload = rng.randbytes(rng.choice([0, 1, 20, 163, 164]))
        data = struct.pack("<IIQ", 1, rng.choice([0, 1, 100, 2**32 - 1]), len(payload)) + payload
    elif kind == "deploy":
        program = key(); pd = find_pda(program, LOADER)
        maxlen = len(code) + rng.choice([0, 0, 100, 5000, 5000, -1, 10 * 1024 * 1024, 2**62])
        s.add(key(), 10**12, b"", SYSTEM, w=True, s=True)                        # payer
        s.add(pd, rng.choice([0, 0, 0, 5, 10**10]), b"", SYSTEM, w=True)         # program data
        s.add(program, rent_min(36), bytes(36), LOADER, w=True)
        s.add(key(), rent_min(37 + len(code)), st_buffer(auth) + code, LOADER, w=True)
        s.add(RENT, None, None, None); s.add(CLOCK, None, None, None)
        s.add(SYSTEM, 1, b"system_program", NATIVE_LOADER, executable=True)
        s.add(auth, 1, b"", SYSTEM, s=True)
        data = struct.pack("<IQ", 2, maxlen)
    elif kind == "upgrade":
        program = key(); pd = key()
        pdlen = 45 + len(code) + rng.choice([0, 0, 8, 2000])
        s.add(pd, rent_min(pdlen), st_programdata(old_slot, auth) + rng.randbytes(pdlen - 45), LOADER, w=True)
        s.add(program, rent_min(36), st_program(pd), LOADER, w=True, executable=True)
        s.add(key(), rent_min(37 + len(code)) + rng.choice([0, 7]), st_buffer(auth) + code, LOADER, w=True)
        s.add(key(), rng.choice([0, 1000]), b"", SYSTEM, w=True)                 # spill
        s.add(RENT, None, None, None); s.add(CLOCK, None, None, None)
        s.add(auth, 1, b"", SYSTEM, s=True)
        data = struct.pack("<I", 3)
    elif kind in ("setauth", "setauthc"):
        state = rng.choice([st_buffer(auth) + bytes(20), st_programdata(old_slot, auth) + code])
        s.add(key(), rent_min(len(state)), state, LOADER, w=True)
        s.add(auth, 1, b"", SYSTEM, s=True)
        if kind == "setauthc" or rng.random() < 0.6: s.add(key(), 1, b"", SYSTEM, s=kind == "setauthc")
        data = struct.pack("<I", 4 if kind == "setauth" else 7)
    elif kind == "close_uninit":
        s.add(key(), 5000, struct.pack("<I", 0) + bytes(rng.choice([0, 33])), LOADER, w=True)
        s.add(key(), 1, b"", SYSTEM, w=True)
        data = struct.pack("<I", 5)
    elif kind == "close_buffer":
        s.add(key(), 5000, st_buffer(auth) + code, LOADER, w=True)
        s.add(key(), 1, b"", SYSTEM, w=True)
        s.add(auth, 1, b"", SYSTEM, s=True)
        data = struct.pack("<I", 5)
    elif kind == "close_pd":
        program = key(); pd = key()
        s.add(pd, 5000, st_programdata(old_slot, auth) + code, LOADER, w=True)
        s.add(key(), 1, b"", SYSTEM, w=True)
        s.add(auth, 1, b"", SYSTEM, s=True)
        s.add(program, rent_min(36), st_program(pd), LOADER, w=True, executable=True)
        data = struct.pack("<I", 5)
    else:
        program = key(); pd = key()
        add = rng.choice([1, 100, 10240, 10240, 20000])
        pdlen = 45 + len(code)
        s.add(pd, rent_min(pdlen) + rng.choice([0, 0, 10**10]), st_programdata(old_slot, auth) + code, LOADER, w=True)
        s.add(program, rent_min(36), st_program(pd), LOADER, w=True, executable=True)
        s.add(SYSTEM, 1, b"system_program", NATIVE_LOADER, executable=True)
        s.add(key(), 10**12, b"", SYSTEM, w=True, s=True)
        data = struct.pack("<II", 6, add)
    # Perturb.
    real = [a for a in s.accts if a["lamports"] is not None]
    for _ in range(rng.choice([0, 0, 1, 1, 1, 2])):
        p = rng.randrange(14)
        a = rng.choice(real); i = rng.choice(s.ia)
        if p == 0: i[1] = not i[1]
        elif p == 1: i[2] = not i[2]
        elif p == 2: a["owner"] = rng.choice([SYSTEM, LOADER, key()])
        elif p == 3 and a["data"]: a["data"] = struct.pack("<I", rng.randrange(5)) + a["data"][4:]
        elif p == 4: a["data"] = a["data"][:rng.choice([0, 3, 4, 5, 12, 36, 37, 44, 45])]
        elif p == 5: a["lamports"] = rng.choice([0, 1, a["lamports"] // 2, 2**64 - 1])
        elif p == 6 and len(a["data"]) >= 13 and a["data"][:4] == b"\3\0\0\0":
            a["data"] = a["data"][:4] + struct.pack("<Q", slot) + a["data"][12:]
        elif p == 7 and len(a["data"]) > 5:
            off = 4 if a["data"][:4] == b"\1\0\0\0" else 12
            if len(a["data"]) > off: a["data"] = a["data"][:off] + bytes([rng.choice([0, 1, 2])]) + a["data"][off + 1:]
        elif p == 8 and len(s.ia) > 1: s.ia.pop()
        elif p == 9: a["key"] = key()
        elif p == 10 and len(s.ia) > 1: s.ia[rng.randrange(len(s.ia))] = list(rng.choice(s.ia))
        elif p == 11: data = data[:rng.randrange(len(data) + 1)]
        elif p == 12: data = struct.pack("<I", rng.randrange(11)) + data[4:]
        elif p == 13: a["executable"] = not a["executable"]
    msg = [acct(LOADER, 1, b"bpf_loader_upgradeable", NATIVE_LOADER, True)]
    remap = {}
    for n, a in enumerate(s.accts):
        if a["lamports"] is None: continue
        remap[n] = len(msg); msg.append(acct(a["key"], a["lamports"], a["data"], a["owner"], a["executable"]))
    extra = [v for k, v in sysvars.items()]
    sysidx = {k: len(msg) + n for n, k in enumerate(sysvars)}
    iaccts = []
    for n, w, sg in s.ia:
        a = s.accts[n]
        idx = remap[n] if n in remap else sysidx[a["key"]]
        iaccts.append(encode([(1, 0, idx)] + ([(2, 0, 1)] if w else []) + ([(3, 0, 1)] if sg else [])))
    fset = next(v for f, w, v in fields(tictx) if f == 10)
    ictx = encode([(1, 2, LOADER)] + [(3, 2, a) for a in msg + extra] + [(4, 2, a) for a in iaccts] +
                  [(5, 2, data), (6, 0, rng.choice([400000] * 10 + [2369, 2500])), (10, 2, fset)])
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
    made = 0
    while made < int(count):
        inp = build(rng, template, feats)
        sz = ctypes.c_ulong(len(buf))
        if not lib.sol_compat_instr_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp))):
            continue
        open(os.path.join(dst, f"loader_{seed}_{made:05d}.fix"), "wb").write(
            encode([(1, 2, meta), (2, 2, inp), (3, 2, buf.raw[:sz.value])]))
        made += 1
    print(f"{made} fixtures")

if __name__ == "__main__":
    main()
