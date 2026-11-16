#!/usr/bin/env python3
"""Generate random sBPF programs for the Firedancer VM differential test.

usage: gen.py <fd_vm_oracle binary> <count> <seed>   -> case lines on stdout

The set of opcodes valid in each sBPF version is probed from the oracle
itself, so the generator needs no opcode table of its own.  Programs are
biased towards passing verification and towards the interesting edges:
tight compute budgets, jumps and calls inside the program, and memory
accesses near region boundaries.
"""
import random, subprocess, sys

M32, M64 = (1 << 32) - 1, (1 << 64) - 1

def word(op, dst=0, src=0, off=0, imm=0):
    return op | (dst << 8) | (src << 12) | ((off & 0xffff) << 16) | ((imm & M32) << 32)

def rotl(x, n): return ((x << n) | (x >> (32 - n))) & M32

def pchash(pc):
    x = pc & M32
    x = (x * 0xcc9e2d51) & M32; x = rotl(x, 15); x = (x * 0x1b873593) & M32
    x = rotl(x, 13); x = (x * 5 + 0xe6546b64) & M32
    x = rotl(x, 13); x = (x * 5 + 0xe6546b64) & M32
    x ^= 8; x ^= x >> 16; x = (x * 0x85ebca6b) & M32
    x ^= x >> 13; x = (x * 0xc2b2ae35) & M32; x ^= x >> 16
    return x

def case_line(ver, cu, heap, text, regs, inp):
    return " ".join([f"{ver:x}", f"{cu:x}", f"{heap:x}", f"{len(text):x}"]
                    + [f"{w:x}" for w in text] + [f"{r:x}" for r in regs]
                    + [inp.hex() if inp else "-"])

def run_oracle(oracle, lines):
    out = subprocess.run([oracle, "--log-path", ""], input="\n".join(lines) + "\n",
                         capture_output=True, text=True, check=True).stdout
    return out.splitlines()

PROBE_IMMS = [16, 0, 1, 31, 32, 63, 64]

def probe(oracle):
    """valid[ver][op] = immediate constraint of each opcode the verifier
    accepts: None, "div" (non-zero), "sh32", "sh64" or "end"."""
    lines, keys = [], []
    for ver in range(4):
        for op in range(256):
            for im in PROBE_IMMS:
                text = [word(op, 1, 2, 0, im)]
                if op == 0x18: text.append(0)
                text.append(0x95)
                lines.append(case_line(ver, 100, 0, text, [0] * 12, b""))
                keys.append((ver, op, im))
    res = run_oracle(oracle, lines)
    ok = {k: r != "vfy" for k, r in zip(keys, res)}
    valid = {v: {} for v in range(4)}
    for ver in range(4):
        for op in range(256):
            if not ok[(ver, op, 16)]: continue
            if not ok[(ver, op, 1)]: kind = "end"
            elif not ok[(ver, op, 0)]: kind = "div"
            elif not ok[(ver, op, 32)]: kind = "sh32"
            elif not ok[(ver, op, 64)]: kind = "sh64"
            else: kind = None
            valid[ver][op] = kind
    return valid

IMMS = [0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 0x7f, 0x80, 0xff, 0x100, 0xffff,
        0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff]

def gen_case(rng, valid):
    ver = rng.choice([0, 0, 1, 2, 2, 3, 3])
    kinds = valid[ver]
    jumps = [o for o in kinds if (o & 7) in (5, 6) and o not in (0x85, 0x8d, 0x95)
             and not (ver == 2 and (o & 7) == 6)]
    ops = [o for o in kinds if o not in jumps]
    n = rng.randint(1, 20)
    rodata = 0 if ver >= 3 else 0x100000000
    slots = []          # (kind, fields) one per instruction; lddw takes two words
    def reg(): return rng.choice([rng.randint(0, 9)] * 150 + [10, 11])
    def imm(op=None):
        kind = kinds.get(op)
        if rng.random() < 0.01: kind = None      # occasionally violate the constraint
        if kind == "end": return rng.choice([16, 32, 64])
        if kind == "sh32": return rng.randint(0, 31)
        if kind == "sh64": return rng.randint(0, 63)
        v = rng.choice(IMMS + [rng.getrandbits(32), rng.randint(0, 70)])
        return v or 1 if kind == "div" else v
    for _ in range(n):
        r = rng.random()
        if r < 0.15 and jumps:
            slots.append(("jmp", rng.choice(jumps), reg(), rng.randint(0, 10), imm()))
        elif r < 0.20:
            slots.append(("call",))
        elif r < 0.23:
            slots.append(("callx",))
        elif r < 0.25:
            slots.append(("exit",))
        else:
            op = rng.choice(ops)
            slots.append(("op", op, reg(), rng.randint(0, 10),
                          rng.choice([0, 0, 1, 2, 4, 7, 8, 16, -1, -8, -16, 0x7fff, -0x8000,
                                      rng.randint(-40, 40)]), imm(op)))
    # First pass: word index of each slot.
    idx, pos = [], 0
    for s in slots:
        idx.append(pos)
        two = (s[0] == "op" and s[1] == 0x18) or s[0] == "callx"
        pos += 2 if (two and (s[0] == "op" or ver != 2)) else (3 if two else 1)
    total = pos + 1
    def target(): return rng.choice(idx + [total - 1]) if rng.random() < 0.985 else rng.randint(-3, total + 3)
    text = []
    for i, s in enumerate(slots):
        here = idx[i]
        if s[0] == "jmp":
            _, op, d, sr, im = s
            off = target() - here - 1 if rng.random() < 0.99 else rng.randint(-5, 25)
            text.append(word(op, d, sr, off, im))
        elif s[0] == "call":
            t = target()
            if ver >= 3:
                text.append(word(0x85, 0, rng.choice([1] * 8 + [0, 2]), 0, t - here - 1))
            else:
                text.append(word(0x85, 0, rng.randint(0, 2), 0,
                                 rng.choice([pchash(t)] * 8 + [0x71e3cf81, rng.getrandbits(32)])))
        elif s[0] == "callx":
            # Load a text address into a register, then call through it.
            r = rng.randint(0, 9)
            addr = (0x100000000 + 8 * target()) if rng.random() < 0.85 else (rodata + rng.randint(0, 64))
            if ver == 2:
                text.append(word(0xb4, r, 0, 0, addr & M32))
                text.append(word(0xf7, r, 0, 0, addr >> 32))
            else:
                text.append(word(0x18, r, 0, 0, addr & M32))
                text.append(word(0x00, 0, 0, 0, addr >> 32))
            text.append(word(0x8d, r if ver >= 3 else rng.randint(0, 9), r, 0, r))
        elif s[0] == "exit":
            text.append(0x95)
        else:
            _, op, d, sr, off, im = s
            text.append(word(op, d, sr, off, im))
            if op == 0x18: text.append(word(0, 0, 0, 0, rng.getrandbits(32)))
    text.append(0x95)
    inp = bytes(rng.getrandbits(8) for _ in range(rng.choice([0, 1, 7, 8, 16, 33, 64])))
    heap = rng.choice([0, 0x8000])
    def val():
        base = rng.choice([0, 0, rodata, 0x200000000, 0x300000000, 0x400000000, 0x500000000])
        if base == 0 and rng.random() < 0.5:
            return rng.choice([rng.getrandbits(64), rng.randint(0, 70), M64, 1 << 63, (1 << 31), M32])
        off = rng.choice([0, 1, 8, 0xff0, 0xff8, 0xffc, 0x1000, 0x1ff8, 0x2000, 0x7ff8, 0x8000,
                          0x3fff8, 0x40000, len(inp), max(len(inp) - 8, 0), rng.randint(0, 80)])
        return (base + off + rng.choice([0, 0, 0, -1, -8])) & M64
    regs = [val() for _ in range(12)]
    regs[10] = 0x200000000 + (0x40000 if ver in (1, 2) else 0x1000)
    cu = rng.choice([10000] * 5 + [rng.randint(0, 2 * total + 2)] * 4 + [total, total - 1, 1, 0])
    return case_line(ver, max(cu, 0), heap, text, regs, inp)

def main():
    oracle, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    valid = probe(oracle)
    for _ in range(count):
        print(gen_case(rng, valid))

if __name__ == "__main__":
    main()
