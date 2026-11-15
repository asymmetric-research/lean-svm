#!/usr/bin/env python3
"""Re-run solfuzz fixtures through Firedancer with extra feature gates.

usage: rebaseline.py <firedancer checkout> <kind> <fixture dir> <out dir> [feature ...]

kind: instr | syscall

The public fixtures exercise some gates rarely or never (for example
virtual_address_space_adjustments with CPI).  This tool takes existing
fixtures, enables the given features in their input, runs Firedancer's own
fuzz harness (libfd_exec_sol_compat.so, built with
`make CC=clang <objdir>/lib/libfd_exec_sol_compat.so`) and writes fixtures
with Firedancer's effects.  With no features it checks that Firedancer
reproduces the stored effects, which validates the tool itself.

The results are Firedancer-only oracles: unlike the public fixtures they
have not been cross-checked against Agave.
"""
import ctypes, json, os, struct, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, b58decode

def enc_varint(x):
    out = bytearray()
    while True:
        c = x & 0x7f; x >>= 7
        if x: out.append(c | 0x80)
        else: out.append(c); return bytes(out)

def encode(fs):
    out = bytearray()
    for f, w, v in fs:
        out += enc_varint((f << 3) | w)
        if w == 0: out += enc_varint(v)
        elif w == 2: out += enc_varint(len(v)) + v
        else: out += v
    return bytes(out)

def edit(msg, path, fn):
    """Apply fn to the sub-message at `path` (list of field numbers)."""
    if not path: return fn(msg)
    fs = fields(msg); done = False; out = []
    for f, w, v in fs:
        if f == path[0] and w == 2 and not done:
            v = edit(v, path[1:], fn); done = True
        out.append((f, w, v))
    if not done: out.append((path[0], 2, edit(b"", path[1:], fn)))
    return encode(out)

def add_features(ids):
    def fn(msg):
        have = set(); out = []
        for f, w, v in fields(msg):
            if f == 1 and w == 2: have |= {struct.unpack_from("<Q", v, k)[0] for k in range(0, len(v), 8)}
            elif f == 1 and w == 1: have.add(struct.unpack("<Q", v)[0])
            else: out.append((f, w, v))
        have |= set(ids)
        packed = b"".join(struct.pack("<Q", x) for x in sorted(have))
        return encode([(1, 2, packed)] + out)
    return fn

def main():
    fd, kind, src, dst = sys.argv[1:5]
    names = sys.argv[5:]
    fmap = {f["name"]: f["pubkey"] for f in
            json.load(open(os.path.join(fd, "src/flamenco/features/feature_map.json")))}
    ids = [struct.unpack("<Q", b58decode(fmap[n])[:8])[0] for n in names]
    obj = subprocess.check_output(["make", "--silent", "CC=clang", "objdir"], cwd=fd).decode().strip()
    lib = ctypes.CDLL(os.path.join(fd, obj, "lib", "libfd_exec_sol_compat.so"))
    lib.sol_compat_init(ctypes.c_int(4))
    fn = {"instr": lib.sol_compat_instr_execute_v1,
          "syscall": lib.sol_compat_vm_syscall_execute_v1}[kind]
    fn.restype = ctypes.c_int
    # Path of the feature set inside the fixture input.
    path = {"instr": [10], "syscall": [2, 10]}[kind]
    os.makedirs(dst, exist_ok=True)
    buf = ctypes.create_string_buffer(64 << 20)
    n = same = failed = 0
    for root, _, files in os.walk(src):
        for name in sorted(files):
            if not name.endswith(".fix"): continue
            fix = fields(open(os.path.join(root, name), "rb").read())
            inp = next(v for f, w, v in fix if f == 2)
            exp = next((v for f, w, v in fix if f == 3), b"")
            if ids: inp = edit(inp, path, add_features(ids))
            sz = ctypes.c_ulong(len(buf))
            ok = fn(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp)))
            n += 1
            if not ok: failed += 1; continue
            out = buf.raw[:sz.value]
            if out == exp: same += 1
            new = [(f, w, inp if f == 2 else out if f == 3 else v) for f, w, v in fix]
            if not any(f == 3 for f, _, _ in new): new.append((3, 2, out))
            open(os.path.join(dst, name), "wb").write(encode(new))
    print(f"{n} fixtures, {failed} without effects, {same} with unchanged effects")

if __name__ == "__main__":
    main()
