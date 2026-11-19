#!/usr/bin/env python3
"""Re-run solfuzz fixtures through Firedancer with extra feature gates.

usage: rebaseline.py <firedancer checkout> <kind> <fixture dir> <out dir> [feature ...]

Feature arguments: see `feature_edit`.

kind: instr | syscall | txn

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
import ctypes, json, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, b58decode

def enc_varint(x):
    if x < 0: raise ValueError("negative varint")   # would never terminate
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

FEATURE_OWNER = b58decode("Feature111111111111111111111111111111111111")

def pending_features(accts):
    """Ids (first 8 bytes) of feature accounts that are not yet activated:
    owned by the feature program, data an Option<u64> holding None."""
    out = set()
    for a in accts:
        if isinstance(a, (bytes, bytearray)):
            fs = {f: v for f, w, v in fields(a) if f in (1, 6, 9)}
            key, owner, data = fs.get(1, b""), fs.get(6, b""), fs.get(9, b"")
        else: key, owner, data = a["key"], a["owner"], a["data"]
        if owner == FEATURE_OWNER and len(key) == 32 and data[:1] == b"\0":
            out.add(struct.unpack("<Q", key[:8])[0])
    return out

def feature_edit(fd, names, rng=None):
    """An editor for a fixture's FeatureSet message, from feature arguments:

      name            enable the gate
      ~name           enable it in about half of the fixtures (needs rng)
      =mainnet        first replace the fixture's set by the gates active on
                      mainnet (data/mainnet_features.json)
      =mainnet+       likewise, plus the gates pending activation
    """
    here = os.path.dirname(os.path.abspath(__file__))
    flist = json.load(open(os.path.join(fd, "src/flamenco/features/feature_map.json")))
    fmap = {f["name"]: f["pubkey"] for f in flist}
    # Firedancer's harness rejects gates it does not implement.
    implemented = {f["pubkey"] for f in flist if f.get("implemented", 1)}
    fid = lambda key: struct.unpack("<Q", b58decode(key)[:8])[0]
    base = None; fixed = []; optional = []
    for n in names:
        if n in ("=mainnet", "=mainnet+"):
            snap = json.load(open(os.path.join(here, "..", "..", "data", "mainnet_features.json")))
            base = {fid(k) for k, v in snap["features"].items() if k in implemented and
                    (isinstance(v, int) or (v == "pending" and n.endswith("+")))}
        elif n.startswith("~"): optional.append(fid(fmap[n[1:]]))
        else: fixed.append(fid(fmap[n]))
    def fn(msg, accts=()):
        """`accts`: the fixture's accounts (encoded, or dicts with key, owner and
        data). A gate whose feature account is pending there is left inactive:
        listing it active as well is a state no cluster reaches, and Firedancer
        and Agave resolve it differently (one keeps the stored rent, the other
        derives it from the gate)."""
        have = set(); out = []
        for f, w, v in fields(msg):
            if f == 1 and w == 2: have |= {struct.unpack_from("<Q", v, k)[0] for k in range(0, len(v), 8)}
            elif f == 1 and w == 1: have.add(struct.unpack("<Q", v)[0])
            else: out.append((f, w, v))
        if base is not None: have = set(base)
        have |= set(fixed) | {x for x in optional if rng.random() < 0.5}
        have -= pending_features(accts)
        packed = b"".join(struct.pack("<Q", x) for x in sorted(have))
        return encode([(1, 2, packed)] + out)
    return fn

def main():
    fd, kind, src, dst = sys.argv[1:5]
    names = sys.argv[5:]
    fedit = feature_edit(fd, names, random.Random(0))
    obj = subprocess.check_output(["make", "--silent", "CC=clang", "objdir"], cwd=fd).decode().strip()
    lib = ctypes.CDLL(os.path.join(fd, obj, "lib", "libfd_exec_sol_compat.so"))
    lib.sol_compat_init(ctypes.c_int(4))
    fn = {"instr": lib.sol_compat_instr_execute_v1,
          "syscall": lib.sol_compat_vm_syscall_execute_v1,
          "txn": lib.sol_compat_txn_execute_v1}[kind]
    fn.restype = ctypes.c_int
    # Path of the feature set inside the fixture input.
    path = {"instr": [10], "syscall": [2, 10], "txn": [6, 7]}[kind]
    os.makedirs(dst, exist_ok=True)
    buf = ctypes.create_string_buffer(64 << 20)
    n = same = failed = 0
    for root, _, files in os.walk(src):
        for name in sorted(files):
            if not name.endswith(".fix"): continue
            fix = fields(open(os.path.join(root, name), "rb").read())
            inp = next(v for f, w, v in fix if f == 2)
            exp = next((v for f, w, v in fix if f == 3), b"")
            if names: inp = edit(inp, path, fedit)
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
