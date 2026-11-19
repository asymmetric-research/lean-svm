"""Shared driver for block generators that build each block one transaction
at a time with Firedancer as oracle.

`build(rng, fix, feats)` returns `(enc, candidates)` (or None), where
`enc(txns)` encodes a block input. A candidate is kept when the block
including it is still valid. A rejected transaction invalidates the whole
block and hides every later one, so dropping it makes every kept
transaction a comparison point.
"""
import ctypes, os, random, struct, subprocess
from fixture_features import fields
from rebaseline import encode, feature_edit

def run_block(lib, buf, inp):
    """Firedancer's block output for `inp`, run in a child (b"" on failure)."""
    r, w = os.pipe(); pid = os.fork()
    if pid == 0:
        os.close(r); devnull = os.open(os.devnull, os.O_WRONLY); os.dup2(devnull, 1); os.dup2(devnull, 2)
        sz = ctypes.c_ulong(len(buf))
        ok = lib.sol_compat_block_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp)))
        os.write(w, buf.raw[:sz.value] if ok else b""); os._exit(0)
    os.close(w); out = b""
    while True:
        c = os.read(r, 1 << 20)
        if not c: break
        out += c
    os.waitpid(pid, 0)
    return out

def greedy_main(argv, build, prefix, max_txns=8, accept=None):
    """argv: <firedancer> <block fixture dir> <out dir> <count> <seed> [[~]feature ...].
    `accept(name)` filters template file names."""
    fd, src, dst, count, seed = argv[:5]
    names = argv[5:]
    obj = subprocess.check_output(["make", "--silent", "CC=clang", "objdir"], cwd=fd).decode().strip()
    lib = ctypes.CDLL(os.path.join(fd, obj, "lib", "libfd_exec_sol_compat.so"))
    lib.sol_compat_init(ctypes.c_int(4))
    rng = random.Random(int(seed))
    feats = feature_edit(fd, names, rng)
    files = [n for n in sorted(os.listdir(src)) if accept is None or accept(os.path.join(src, n))]
    os.makedirs(dst, exist_ok=True)
    buf = ctypes.create_string_buffer(64 << 20)
    made = 0; tried = 0
    while made < int(count) and tried < 20 * int(count):
        tried += 1
        fix = open(os.path.join(src, rng.choice(files)), "rb").read()
        meta = next((v for f, w, v in fields(fix) if f == 1), b"")
        try: res = build(rng, fix, feats)
        except (ValueError, IndexError, KeyError, struct.error): continue
        if res is None: continue
        enc, cand = res
        keep = []; out = b""
        for t in cand:
            o = run_block(lib, buf, enc(keep + [t]))
            if o and not next((v for f, w, v in fields(o) if f == 1), 0):
                keep.append(t); out = o
            if len(keep) == max_txns: break
        if len(keep) < 2: continue
        open(os.path.join(dst, f"{prefix}_{seed}_{made:05d}.fix"), "wb").write(
            encode([(1, 2, meta), (2, 2, enc(keep)), (3, 2, out)]))
        made += 1
    print(f"{made} fixtures from {tried} candidates")
