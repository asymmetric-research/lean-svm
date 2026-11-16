#!/usr/bin/env python3
"""Generate instruction fixtures that run real sBPF programs, with Firedancer as oracle.

usage: gen_prog.py <firedancer checkout> <template instr .fix> <out dir> <count> <seed> [feature ...]

Each fixture has one to three generated programs and a few data accounts.
A program is straight-line sBPF v0 code in a minimal ELF: it locates its
accounts in the input region, then runs a random script of

  * stores to and loads from account data (also just past its end),
  * lamport moves between accounts, length and owner changes,
  * invocations of another generated program (or itself, or a caller)
    through sol_invoke_signed_c on a subset of its accounts,
  * sol_get_processed_sibling_instruction,

folding what it reads into a checksum that it publishes as return data, and
returns success or an error.  This covers what the public fixtures and
gen_cpi.py cannot: programs that touch their memory before and after an
invocation, nested and recursive invocations, callees that resize accounts.
"""
import ctypes, json, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode, edit, feature_edit
from gen_cpi import acct, SYSTEM, BPF_LOADER, SYSVAR_OWNER

# Stack frame layout, as offsets from r10.
def BASE(k): return -8 * (k + 1)
CHK, INSTR, DATA, METAS, INFOS = -72, -120, -136, -264, -712
SIB_HDR, SIB_PID, SIB_DATA, SIB_METAS = -728, -760, -792, -928

class Asm:
    def __init__(self): self.code = []; self.relocs = []
    def ins(self, op, dst=0, src=0, off=0, imm=0):
        self.code.append(struct.pack("<BBhi", op, (src << 4) | dst, off, imm))
    def mov(self, d, imm): self.ins(0xb7, d, imm=imm)
    def movr(self, d, s): self.ins(0xbf, d, s)
    def add(self, d, imm): self.ins(0x07, d, imm=imm)
    def addr(self, d, s): self.ins(0x0f, d, s)
    def sub(self, d, imm): self.ins(0x17, d, imm=imm)
    def mul(self, d, imm): self.ins(0x27, d, imm=imm)
    def andi(self, d, imm): self.ins(0x57, d, imm=imm)
    def lsh(self, d, imm): self.ins(0x67, d, imm=imm)
    def ldxb(self, d, s, off): self.ins(0x71, d, s, off)
    def ldxdw(self, d, s, off): self.ins(0x79, d, s, off)
    def stb(self, d, off, imm): self.ins(0x72, d, off=off, imm=imm)
    def stdw(self, d, off, imm): self.ins(0x7a, d, off=off, imm=imm)
    def stxdw(self, d, off, s): self.ins(0x7b, d, s, off)
    def call(self, sym):
        self.relocs.append((len(self.code), sym)); self.ins(0x85, imm=-1)
    def exit(self): self.ins(0x95)
    def fold(self, r):          # checksum r9 = r9 * 31 + r
        self.mul(9, 31); self.addr(9, r)

SYMS = ["sol_invoke_signed_c", "sol_set_return_data", "sol_get_processed_sibling_instruction"]

def elf(a):
    text = b"".join(a.code)
    def pad8(b): return b + bytes(-len(b) % 8)
    dynstr = b"\0" + b"".join(s.encode() + b"\0" for s in SYMS)
    name_off = {}; o = 1
    for s in SYMS: name_off[s] = o; o += len(s) + 1
    dynsym = bytes(24) + b"".join(struct.pack("<IBBHQQ", name_off[s], 0x10, 0, 0, 0, 0) for s in SYMS)
    shstr = b"\0.text\0.dynsym\0.dynstr\0.rel.dyn\0.dynamic\0.shstrtab\0"
    off_text = 64 + 56
    off_dynsym = off_text + len(pad8(text))
    off_dynstr = off_dynsym + len(dynsym)
    off_rel = off_dynstr + len(pad8(dynstr))
    rel = b"".join(struct.pack("<QQ", off_text + 8 * pc, ((SYMS.index(s) + 1) << 32) | 10) for pc, s in a.relocs)
    off_dyn = off_rel + len(rel)
    dyn = struct.pack("<10Q", 17, off_rel, 18, len(rel), 19, 16, 6, off_dynsym, 0, 0)
    off_shstr = off_dyn + len(dyn)
    off_sh = off_shstr + len(pad8(shstr))
    def sh(name, typ, flags, off, size, link=0, entsize=0):
        return struct.pack("<IIQQQQIIQQ", shstr.index(name.encode() + b"\0") if name else 0,
                           typ, flags, off if typ else 0, off if typ else 0, size, link, 0, 8 if typ else 0, entsize)
    shdrs = [sh("", 0, 0, 0, 0), sh(".text", 1, 6, off_text, len(text)),
             sh(".dynsym", 11, 2, off_dynsym, len(dynsym), 3, 24), sh(".dynstr", 3, 2, off_dynstr, len(dynstr)),
             sh(".rel.dyn", 9, 2, off_rel, len(rel), 2, 16), sh(".dynamic", 6, 3, off_dyn, len(dyn), 3, 16),
             sh(".shstrtab", 3, 0, off_shstr, len(shstr))]
    total = off_sh + 64 * len(shdrs)
    eh = b"\x7fELF" + bytes([2, 1, 1, 0]) + bytes(8) + struct.pack(
        "<HHIQQQIHHHHHH", 3, 247, 1, off_text, 64, off_sh, 0, 64, 56, 1, 64, len(shdrs), len(shdrs) - 1)
    ph = struct.pack("<IIQQQQQQ", 1, 5, 0, 0, 0, total, total, 8)
    return eh + ph + pad8(text) + dynsym + pad8(dynstr) + rel + dyn + pad8(shstr) + b"".join(shdrs)

def gen_program(rng, i, sigs, nprog, ndata):
    """Code of program i.  sigs[j]: the global account indices program j is invoked with."""
    sig = sigs[i]
    local = {g: k for k, g in enumerate(sig)}
    data_locals = [local[g] for g in sig if g < ndata]
    prog_local = lambda j: local[ndata + j]
    a = Asm()
    a.mov(9, 0)
    a.movr(6, 1); a.add(6, 8)
    for k in range(len(sig)):
        a.stxdw(10, BASE(k), 6)
        if k + 1 < len(sig):
            a.ldxdw(7, 6, 80); a.addr(6, 7); a.add(6, 88 + 10240 + 7); a.andi(6, -8); a.add(6, 8)
    def read(k, off):
        a.ldxdw(2, 10, BASE(k)); a.ldxb(3, 2, 88 + off); a.fold(3)
    def read_meta(k):
        a.ldxdw(2, 10, BASE(k)); a.ldxdw(3, 2, 72); a.fold(3); a.ldxdw(3, 2, 80); a.fold(3)
        a.ldxdw(3, 2, 40); a.fold(3)
    did_cpi = False
    for _ in range(rng.randint(2, 7)):
        op = rng.choice(["w", "w", "r", "lam", "len", "cpi", "cpi", "sib", "owner"])
        if not data_locals and op in ("w", "r", "lam", "len", "owner"): op = "cpi"
        if op == "w":
            a.ldxdw(2, 10, BASE(rng.choice(data_locals)))
            a.stb(2, 88 + rng.choice([0, 1, 7, 32, 63, 64, 70, 200, 10250, 10400, 20000]), rng.randrange(256))
        elif op == "r":
            read(rng.choice(data_locals), rng.choice([0, 1, 7, 32, 63, 64, 70]))
        elif op == "lam":
            x, y = rng.choice(data_locals), rng.choice(data_locals)
            amt = rng.choice([1, 500, 1000])
            a.ldxdw(2, 10, BASE(x)); a.ldxdw(3, 2, 72); a.sub(3, amt); a.stxdw(2, 72, 3)
            if rng.random() < 0.9:
                a.ldxdw(2, 10, BASE(y)); a.ldxdw(3, 2, 72); a.add(3, amt); a.stxdw(2, 72, 3)
        elif op == "len":
            a.ldxdw(2, 10, BASE(rng.choice(data_locals))); a.ldxdw(3, 2, 80)
            a.add(3, rng.choice([-64, -8, -1, 1, 8, 100, 10240])); a.stxdw(2, 80, 3)
        elif op == "owner":
            k = rng.choice(data_locals); p = prog_local(rng.randrange(nprog))
            a.ldxdw(2, 10, BASE(k)); a.ldxdw(4, 10, BASE(p))
            for w in range(4):
                a.ldxdw(3, 4, 8 + 8 * w); a.stxdw(2, 40 + 8 * w, 3)
        elif op == "sib":
            if rng.random() < 0.5: a.stdw(10, SIB_HDR, 0); a.stdw(10, SIB_HDR + 8, 0)
            a.mov(1, rng.choice([0, 0, 1])); a.movr(2, 10); a.add(2, SIB_HDR)
            a.movr(3, 10); a.add(3, SIB_PID); a.movr(4, 10); a.add(4, SIB_DATA)
            a.movr(5, 10); a.add(5, SIB_METAS)
            a.call("sol_get_processed_sibling_instruction")
            a.fold(0)
            for off in (SIB_HDR, SIB_HDR + 8, SIB_PID, SIB_PID + 24, SIB_DATA, SIB_METAS, SIB_METAS + 32):
                a.ldxdw(3, 10, off); a.fold(3)
        else:
            r = rng.random()
            j = i if r < 0.06 else rng.randrange(nprog) if r < 0.12 else (
                rng.randrange(i + 1, nprog) if i + 1 < nprog else None)
            if j is None: continue
            # Rarely, enough invocations in a row to exhaust the instruction trace.
            burst = 66 if rng.random() < 0.03 else 1
            if sigs[j] is None:
                pool = [g for g in sig if g < ndata]
                rng.shuffle(pool)
                sigs[j] = pool[:rng.randint(0, len(pool))] + [ndata + p for p in range(nprog)]
            if not all(g in local for g in sigs[j]): continue
            metas = [(local[g], g < ndata and rng.random() < 0.9, g < ndata and rng.random() < 0.3)
                     for g in sigs[j]]
            if rng.random() < 0.05 and len(metas) > 1: metas[0] = metas[1]
            for _ in range(burst):
                for n, (k, w, s) in enumerate(metas):
                    a.ldxdw(2, 10, BASE(k)); a.add(2, 8); a.stxdw(10, METAS + 16 * n, 2)
                    a.stb(10, METAS + 16 * n + 8, int(w)); a.stb(10, METAS + 16 * n + 9, int(s))
                infos = list(range(len(sig)))
                if rng.random() < 0.05: infos.pop(rng.randrange(len(infos)))
                rng.shuffle(infos)
                for n, k in enumerate(infos):
                    o = INFOS + 56 * n
                    a.ldxdw(2, 10, BASE(k))
                    for fo, delta in ((0, 8), (8, 72), (24, 88), (32, 40)):
                        a.movr(3, 2); a.add(3, delta); a.stxdw(10, o + fo, 3)
                    a.ldxdw(3, 2, 80)
                    if rng.random() < 0.05: a.add(3, rng.choice([-1, 1, 8]))
                    a.stxdw(10, o + 16, 3)
                    a.stdw(10, o + 40, 0); a.stdw(10, o + 48, 0)
                dlen = rng.randint(0, 16)
                a.stdw(10, DATA, rng.randrange(1 << 31)); a.stdw(10, DATA + 8, rng.randrange(1 << 31))
                a.ldxdw(2, 10, BASE(prog_local(j))); a.add(2, 8); a.stxdw(10, INSTR, 2)
                a.movr(2, 10); a.add(2, METAS); a.stxdw(10, INSTR + 8, 2)
                a.stdw(10, INSTR + 16, len(metas))
                a.movr(2, 10); a.add(2, DATA); a.stxdw(10, INSTR + 24, 2)
                a.stdw(10, INSTR + 32, dlen)
                a.movr(1, 10); a.add(1, INSTR); a.movr(2, 10); a.add(2, INFOS)
                a.mov(3, len(infos)); a.mov(4, 0); a.mov(5, 0)
                a.call("sol_invoke_signed_c")
            did_cpi = True
            # Look at what the callee left behind.
            for k in data_locals:
                read_meta(k)
                if rng.random() < 0.7: read(k, rng.choice([0, 7, 32, 55, 56, 62, 63]))
    for k in data_locals:
        if rng.random() < 0.5: read_meta(k)
    a.stxdw(10, CHK, 9); a.movr(1, 10); a.add(1, CHK); a.mov(2, 8); a.call("sol_set_return_data")
    # Return success, a custom error, or one of the builtin program errors
    # (which live in the upper half of r0).
    r = rng.random()
    if r < 0.82: a.mov(0, 0)
    elif r < 0.9: a.mov(0, rng.choice([1, 7, 1 << 20]))
    else: a.mov(0, rng.randint(1, 28)); a.lsh(0, 32)
    a.exit()
    return elf(a)

def build(rng, template, feats):
    nprog = rng.randint(1, 3)
    ndata = rng.randint(1, 3)
    pkeys = [rng.randbytes(32) for _ in range(nprog)]
    datas = []
    for _ in range(ndata):
        datas.append(dict(key=rng.randbytes(32), lamports=rng.choice([1, 1000, 10**9, 2**40]),
                          data=rng.randbytes(rng.choice([0, 1, 8, 33, 64, 64])),
                          owner=rng.choice(pkeys + pkeys + [SYSTEM]),
                          writable=rng.random() < 0.9, signer=rng.random() < 0.5))
    sigs = [None] * nprog
    sigs[0] = list(range(ndata)) + [ndata + p for p in range(nprog)]
    elfs = []
    for i in range(nprog):
        if sigs[i] is None: sigs[i] = [ndata + p for p in range(nprog)]
        elfs.append(gen_program(rng, i, sigs, nprog, ndata))
    tictx = sub(template, 2)
    sysvars = [v for f, w, v in fields(tictx) if f == 3 and sub(v, 6) == SYSVAR_OWNER]
    fset = next(v for f, w, v in fields(tictx) if f == 10)
    msg = [acct(d["key"], d["lamports"], d["data"], d["owner"]) for d in datas]
    msg += [acct(k, 1, e, BPF_LOADER, True) for k, e in zip(pkeys, elfs)]
    iaccts = [encode([(1, 0, i)] + ([(2, 0, 1)] if d["writable"] else []) + ([(3, 0, 1)] if d["signer"] else []))
              for i, d in enumerate(datas)]
    iaccts += [encode([(1, 0, ndata + p)]) for p in range(nprog)]
    ictx = encode([(1, 2, pkeys[0])] + [(3, 2, a) for a in msg + sysvars] + [(4, 2, a) for a in iaccts] +
                  [(5, 2, rng.randbytes(rng.randint(0, 8))), (6, 0, 400000), (10, 2, fset)])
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
        open(os.path.join(dst, f"prog_{seed}_{made:05d}.fix"), "wb").write(
            encode([(1, 2, meta), (2, 2, inp), (3, 2, buf.raw[:sz.value])]))
        made += 1
    print(f"{made} fixtures")

if __name__ == "__main__":
    main()
