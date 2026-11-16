#!/usr/bin/env python3
"""Generate cross-program-invocation syscall fixtures with Firedancer as oracle.

usage: gen_cpi.py <firedancer checkout> <template .fix> <out dir> <count> <seed> [feature ...]

The public CPI fixtures almost all fail before the callee runs, and none
succeeds with virtual_address_space_adjustments.  This generator builds
well-formed invocations of the system program (transfer, allocate, assign)
from a random set of accounts (some of them program derived addresses the
caller signs for, some executable), with the caller's AccountInfo structures laid
out in the heap exactly as the Rust or C SDK would, then perturbs them a
little (claimed data lengths, a pointer, a flag).  Addresses of the
serialized accounts come from Firedancer's own serializer
(sol_compat_vm_serialize_execute_v1); expected effects from its syscall
harness.  Sysvar accounts and the base feature set are taken from the
template fixture.
"""
import ctypes, hashlib, json, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode, edit, feature_edit

HEAP = 0x300000000
SYSTEM = bytes(32)
NATIVE_LOADER = b58decode("NativeLoader1111111111111111111111111111111")
BPF_LOADER = b58decode("BPFLoader2111111111111111111111111111111111")
BPF_LOADER_DEPRECATED = b58decode("BPFLoader1111111111111111111111111111111111")
SYSVAR_OWNER = b58decode("Sysvar1111111111111111111111111111111111111")

def u64(x): return struct.pack("<Q", x & (2**64 - 1))

def acct(address, lamports, data, owner, executable=False):
    fs = [(1, 2, address), (2, 0, lamports)]
    if executable: fs.append((4, 0, 1))
    fs += [(6, 2, owner), (9, 2, data)]
    return encode(fs)

class Heap:
    def __init__(self): self.b = bytearray()
    def alloc(self, data, align=8):
        while len(self.b) % align: self.b.append(0)
        addr = HEAP + len(self.b)
        self.b += data
        return addr

def scenario(rng, deprecated):
    program = rng.randbytes(32)
    n = rng.randint(1, 4)
    accts = []
    for _ in range(n):
        owned = rng.random() < 0.5
        dlen = 0 if (not owned and rng.random() < 0.8) else rng.choice([0, 1, 7, 8, 40, 100])
        accts.append(dict(key=rng.randbytes(32), lamports=rng.choice([0, 1, 1000, 10**9]),
                          data=rng.randbytes(dlen), owner=program if owned else SYSTEM,
                          writable=rng.random() < 0.95, signer=rng.random() < 0.92))
    # Sometimes the first account is an address derived from the caller's
    # program id: the caller can sign for it with the seeds.  (About half of
    # such hashes are on the curve and thus no valid address; Firedancer
    # decides.)
    seeds = None
    if rng.random() < 0.35:
        seeds = [rng.randbytes(rng.choice([0, 1, 8, 32])) for _ in range(rng.randint(0, 3))]
        accts[0]["key"] = hashlib.sha256(b"".join(seeds) + program + b"ProgramDerivedAddress").digest()
        accts[0]["signer"] = False
        if rng.random() < 0.8: accts[0]["owner"] = SYSTEM; accts[0]["data"] = b""
    # ... and sometimes there is an executable account, which is passed
    # through without being synchronised.
    if rng.random() < 0.2:
        accts.append(dict(key=rng.randbytes(32), lamports=1, data=rng.randbytes(rng.choice([0, 300, 1000])),
                          owner=BPF_LOADER, writable=False, signer=False, executable=True))
    return program, accts, seeds

def build(rng, lib, template, feats, abi_c, deprecated):
    program, accts, seeds = scenario(rng, deprecated)
    tin = sub(template, 2)
    tictx = sub(tin, 2)
    sysvars = [v for f, w, v in fields(tictx) if f == 3 and sub(v, 6) == SYSVAR_OWNER]
    loader = BPF_LOADER_DEPRECATED if deprecated else BPF_LOADER
    msg_accts = [acct(program, 1, b"", loader, True), acct(SYSTEM, 1, b"system_program", NATIVE_LOADER, True)]
    msg_accts += [acct(a["key"], a["lamports"], a["data"], a["owner"], a.get("executable", False))
                  for a in accts]
    # Caller instruction: every account, then the system program.
    iaccts = [encode([(1, 0, 2 + i)] + ([(2, 0, 1)] if a["writable"] else []) +
                     ([(3, 0, 1)] if a["signer"] else [])) for i, a in enumerate(accts)]
    iaccts.append(encode([(1, 0, 1)]))
    fset = next(v for f, w, v in fields(tictx) if f == 10)
    ictx = encode([(1, 2, program)] + [(3, 2, a) for a in msg_accts + sysvars] +
                  [(4, 2, a) for a in iaccts] + [(5, 2, rng.randbytes(rng.randint(0, 8))), (6, 0, 200000),
                   (10, 2, fset)])
    ictx = edit(ictx, [10], feats)
    # Where the loader puts each account.
    buf = ctypes.create_string_buffer(1 << 20)
    sz = ctypes.c_ulong(len(buf))
    if not lib.sol_compat_vm_serialize_execute_v1(buf, ctypes.byref(sz), ictx, ctypes.c_ulong(len(ictx))):
        return None
    eff = buf.raw[:sz.value]
    metas = []
    for f, w, v in fields(eff):
        if f == 4:
            g = {ff: vv for ff, ww, vv in fields(v) if ww == 0}
            metas.append((g.get(2, 0), g.get(3, 0), g.get(4, 0), g.get(5, 0)))  # data, key, lamports, owner
    if len(metas) < len(accts): return None
    # The system instruction.
    i = 0 if seeds is not None and rng.random() < 0.8 else rng.randrange(len(accts))
    j = rng.randrange(len(accts))
    kind = rng.choice(["transfer", "transfer", "allocate", "assign"])
    if kind == "transfer":
        data = struct.pack("<IQ", 2, rng.choice([0, 1, 500, 10**9, 2 * 10**9]))
        cm = [(i, True, True), (j, True, False)]
    elif kind == "allocate":
        data = struct.pack("<IQ", 8, rng.choice([0, 1, 64, 5000, 10240, 10241]))
        cm = [(i, True, True)]
    else:
        data = struct.pack("<I", 1) + rng.choice([program, SYSTEM, rng.randbytes(32)])
        cm = [(i, True, True)]
    for _ in range(rng.randint(0, 2)):
        k = rng.randrange(len(accts))
        cm.append((k, rng.random() < 0.5 and accts[k]["writable"], False))
    if rng.random() < 0.08: cm[0] = (cm[0][0], cm[0][1], not cm[0][2])
    h = Heap()
    h.alloc(b"\0" * 16)
    # Account infos for every account (a few dropped).
    infos = []
    for k, a in enumerate(accts):
        if rng.random() < 0.04: continue
        dv, kv, lv, ov = metas[k]
        claimed = len(a["data"])
        r = rng.random()
        if r < 0.25: claimed = max(0, claimed + rng.choice([-9, -1, 1, 8, 100, 10240, 10241]))
        if rng.random() < 0.03: kv += 8
        if rng.random() < 0.03: dv += 1
        flags = bytes([a["signer"], a["writable"], 0]) + bytes(5)
        if abi_c:
            infos.append(u64(kv) + u64(lv) + u64(claimed) + u64(dv) + u64(ov) + u64(0) + flags)
        else:
            lbox = h.alloc(u64(1) + u64(1) + u64(0) + u64(lv))
            dbox = h.alloc(u64(1) + u64(1) + u64(0) + u64(dv) + u64(claimed))
            infos.append(u64(kv) + u64(lbox) + u64(dbox) + u64(ov) + u64(0) + flags)
    rng.shuffle(infos)
    infos_va = h.alloc(b"".join(infos))
    data_va = h.alloc(data, 1)
    if abi_c:
        keys_va = [h.alloc(accts[k]["key"], 1) for k, _, _ in cm]
        metas_va = h.alloc(b"".join(u64(kv) + bytes([w, s]) + bytes(6) for kv, (_, w, s) in zip(keys_va, cm)))
        pid_va = h.alloc(SYSTEM, 1)
        instr_va = h.alloc(u64(pid_va) + u64(metas_va) + u64(len(cm)) + u64(data_va) + u64(len(data)))
    else:
        metas_va = h.alloc(b"".join(accts[k]["key"] + bytes([s, w]) for k, w, s in cm), 1)
        instr_va = h.alloc(u64(metas_va) + u64(len(cm)) + u64(len(cm)) +
                           u64(data_va) + u64(len(data)) + u64(len(data)) + SYSTEM)
    seeds_va = seeds_cnt = 0
    if seeds is not None and rng.random() < 0.95:
        if rng.random() < 0.05: seeds = seeds + [rng.randbytes(33)]
        vecs = b"".join(u64(h.alloc(sd, 1)) + u64(len(sd)) for sd in seeds)
        lists = [u64(h.alloc(vecs)) + u64(len(seeds))]
        # Further seed lists the invocation does not need.
        for _ in range(rng.choice([0, 0, 0, 1, 16])):
            lists.append(u64(h.alloc(u64(h.alloc(b"x", 1)) + u64(1))) + u64(1))
        rng.shuffle(lists)
        seeds_va = h.alloc(b"".join(lists)); seeds_cnt = len(lists)
    vm = encode([(1, 0, 65536), (6 + 1, 0, instr_va), (6 + 2, 0, infos_va), (6 + 3, 0, len(infos)),
                 (6 + 4, 0, seeds_va), (6 + 5, 0, seeds_cnt), (24, 0, 0)])
    name = b"sol_invoke_signed_c" if abi_c else b"sol_invoke_signed_rust"
    inv = encode([(1, 2, name), (2, 2, bytes(h.b))])
    return encode([(1, 2, vm), (2, 2, ictx), (3, 2, inv)])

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
    made = ok_cnt = 0
    while made < int(count):
        inp = build(rng, lib, template, feats, rng.random() < 0.5, rng.random() < 0.15)
        if inp is None: continue
        sz = ctypes.c_ulong(len(buf))
        if not lib.sol_compat_vm_syscall_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp))):
            continue
        out = buf.raw[:sz.value]
        if not any(f == 1 and v for f, w, v in fields(out) if w == 0): ok_cnt += 1
        open(os.path.join(dst, f"gen_{seed}_{made:05d}.fix"), "wb").write(
            encode([(1, 2, meta), (2, 2, inp), (3, 2, out)]))
        made += 1
    print(f"{made} fixtures, {ok_cnt} successful invocations")

if __name__ == "__main__":
    main()
