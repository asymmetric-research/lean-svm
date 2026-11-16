#!/usr/bin/env python3
"""Count, per feature gate, how many solfuzz fixtures enable it.

usage: fixture_features.py <firedancer checkout> <fixture dir> name-substring...

Works on `instr` and `syscall` fixtures (the instruction context carries
the feature set).  Useful before assuming a gate active: it shows how much
fixture coverage the assumption costs.
"""
import base64, json, os, struct, sys

def varint(b, i):
    x = 0; s = 0
    while True:
        c = b[i]; i += 1
        x |= (c & 0x7f) << s; s += 7
        if c < 0x80: return x, i

def fields(b):
    i = 0; out = []
    while i < len(b):
        tag, i = varint(b, i)
        f, w = tag >> 3, tag & 7
        if w == 0: v, i = varint(b, i)
        elif w == 1: v = b[i:i+8]; i += 8
        elif w == 2:
            n, i = varint(b, i); v = b[i:i+n]; i += n
        elif w == 5: v = b[i:i+4]; i += 4
        else: raise ValueError(w)
        out.append((f, w, v))
    return out

def sub(b, n):
    for f, w, v in fields(b):
        if f == n and w == 2: return v
    return None

def b58decode(s):
    al = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    n = 0
    for c in s: n = n * 58 + al.index(c)
    return n.to_bytes(32, "big")

def features_of(fix):
    inp = sub(fix, 2)
    if inp is None: return None
    # syscall fixtures wrap the instruction context in field 2
    ictx = inp
    if sub(inp, 10) is None and sub(inp, 2) is not None:
        ictx = sub(inp, 2)
    fs = sub(ictx, 10)
    if fs is None: return set()
    out = set()
    for f, w, v in fields(fs):
        if f == 1 and w == 2:
            out |= {struct.unpack_from("<Q", v, k)[0] for k in range(0, len(v), 8)}
        elif f == 1 and w == 1:
            out.add(struct.unpack("<Q", v)[0])
    return out

def main():
    fd, d, pats = sys.argv[1], sys.argv[2], sys.argv[3:]
    fmap = json.load(open(os.path.join(fd, "src/flamenco/features/feature_map.json")))
    want = [(f["name"], struct.unpack("<Q", b58decode(f["pubkey"])[:8])[0])
            for f in fmap if any(p in f["name"] for p in pats)]
    on = {n: 0 for n, _ in want}
    total = 0
    for root, _, files in os.walk(d):
        for fn in files:
            if not fn.endswith(".fix"): continue
            fs = features_of(open(os.path.join(root, fn), "rb").read())
            if fs is None: continue
            total += 1
            for n, k in want:
                if k in fs: on[n] += 1
    for n, _ in want:
        print(f"{n}: on in {on[n]} of {total}")

if __name__ == "__main__":
    main()
