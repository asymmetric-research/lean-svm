#!/usr/bin/env python3
"""Generate transaction fixtures with Firedancer as oracle.

usage: gen_txn.py <firedancer checkout> <template txn .fix> <out dir> <count> <seed> [[~]feature ...]

The public transaction fixtures leave several rules of transaction
processing untouched (see docs/STATUS.md).  This generator builds small
system-program transactions around them: fee payers at the boundaries of
the fee and rent checks, blockhashes at the age limit, durable nonces that
are fresh, already advanced or unauthorized (followed by an instruction
that fails, so that the rollback is visible), compute budget instructions,
transactions near the account limit, transfers to the incinerator, and the
instructions sysvar.  Signatures are not checked by the harness.

The template supplies the sysvar accounts and the feature set.
"""
import ctypes, hashlib, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub, b58decode
from rebaseline import encode, feature_edit
from gen_cpi import acct, SYSTEM, NATIVE_LOADER, SYSVAR_OWNER

K = b58decode
RENT = K("SysvarRent111111111111111111111111111111111")
RECENT = K("SysvarRecentB1ockHashes11111111111111111111")
INSTRUCTIONS = K("Sysvar1nstructions1111111111111111111111111")
INCINERATOR = K("1nc1nerator11111111111111111111111111111111")
COMPUTE_BUDGET = K("ComputeBudget111111111111111111111111111111")

def build(rng, template, feats):
    tctx = sub(template, 2)
    tbank = fields(sub(tctx, 6))
    sysvars = [v for f, w, v in fields(tctx) if f == 2 and sub(v, 6) == SYSVAR_OWNER]
    rent = next((sub(v, 9) for v in sysvars if sub(v, 1) == RENT), None)
    if rent is None: raise SystemExit("template lacks rent")
    lpby, thr = struct.unpack_from("<Qd", rent, 0)
    def rent_min(n): return int((128 + n) * lpby * thr)
    key = lambda: rng.randbytes(32)
    # Blockhash queue, oldest first.
    qn = rng.choice([1, 5, 151, 152, 200, 301])
    queue = [(key(), 5000) for _ in range(qn)]
    last = queue[-1][0]
    payer, dest = key(), key()
    keys = [payer, dest, SYSTEM]          # payer signs; the system program is read-only
    nsig, ro_signed, ro_unsigned = 1, 0, 1
    accts = {}
    def put(k, lamports, data=b"", owner=SYSTEM, executable=False):
        accts[k] = acct(k, max(0, lamports), data, owner, executable)
    put(SYSTEM, 1, b"system_program", NATIVE_LOADER, True)
    put(COMPUTE_BUDGET, 1, b"compute_budget_program", NATIVE_LOADER, True)
    amount = rng.choice([0, 1, 1000, rent_min(0)])
    fee = 5000
    payer_lam = rng.choice([fee + amount + rent_min(0)] * 4 + [0, fee - 1, fee, fee + amount, fee + rent_min(0) - 1,
                           fee + amount + rent_min(0) - 1, 2**63])
    payer_data = b""; payer_owner = SYSTEM
    dest_lam = rng.choice([0, 0, rent_min(0), 1])
    blockhash = last
    def transfer(src, dst, lamports): return (2, [src, dst], struct.pack("<IQ", 2, lamports))
    instrs = [transfer(0, 1, amount)]
    kind = rng.choice(["plain", "plain", "age", "nonce", "nonce", "budget", "many", "incinerator", "sysvar",
                       "payer", "dup", "fail"])
    if kind == "age":
        # The newest hash has age 0; 150 is the last valid age.
        age = rng.choice([0, 1, 149, 150, 151, 152, 300])
        blockhash = queue[-1 - age][0] if age < len(queue) else key()
    elif kind == "nonce":
        nonce_key, auth = key(), rng.choice([payer, payer, key()])
        durable = hashlib.sha256(b"DURABLE_NONCE" + last).digest()
        stored = rng.choice([key(), key(), key(), durable])     # equal: already advanced
        blockhash = rng.choice([stored, stored, stored, key()])
        state = struct.pack("<II", rng.choice([1, 1, 1, 0]), rng.choice([1, 1, 1, 0])) + auth + stored + struct.pack("<Q", 5000)
        ndata = state + bytes(80 - len(state)) if rng.random() < 0.9 else state[:rng.choice([8, 40, 79])]
        put(nonce_key, rng.choice([rent_min(80), rent_min(80), rent_min(80) - 1]), ndata, rng.choice([SYSTEM] * 5 + [key()]))
        if rng.random() < 0.15: nonce_key = payer; payer_data = ndata; payer_lam = max(payer_lam, rent_min(80) + fee + amount)
        recent = next((v for v in sysvars if sub(v, 1) == RECENT), None)
        keys = [payer] + ([nonce_key] if nonce_key != payer else []) + [dest, RECENT, SYSTEM]
        if auth != payer and rng.random() < 0.7:
            keys.insert(1, auth); nsig = 2; ro_signed = 1
            put(auth, 1)
        ro_unsigned = 2
        if nonce_key != payer and rng.random() < 0.1:              # the nonce account is not writable
            keys.remove(nonce_key); keys.insert(len(keys) - 2, nonce_key); ro_unsigned = 3
        ix = lambda k: keys.index(k)
        a_idx = ix(auth) if auth in keys else 0
        advance = (ix(SYSTEM), [ix(nonce_key), ix(RECENT), a_idx], struct.pack("<I", 4))
        # A second instruction that may fail, to make the rollback visible.
        amt2 = rng.choice([amount, amount, 2**62])
        instrs = [advance, (ix(SYSTEM), [0, ix(dest)], struct.pack("<IQ", 2, amt2))]
        if rng.random() < 0.1: instrs = instrs[::-1]             # nonce not first
    elif kind == "budget":
        keys = [payer, dest, SYSTEM, COMPUTE_BUDGET]; ro_unsigned = 2
        cb = lambda d: (3, [], d)
        opts = [cb(b"\x02" + struct.pack("<I", rng.choice([0, 1, 150, 449, 450, 200000, 1400001]))),
                cb(b"\x03" + struct.pack("<Q", rng.choice([0, 1, 10**6, 2**63]))),
                cb(b"\x01" + struct.pack("<I", rng.choice([0, 32768, 33000, 65536, 262144, 262145]))),
                cb(b"\x04" + struct.pack("<I", rng.choice([0, 1, 100, 1000, 2**26, 2**27]))),
                cb(b"\x00" + bytes(8)), cb(b"\x02"), cb(b"")]
        extra = rng.sample(opts, rng.choice([1, 1, 2, 3]))
        if rng.random() < 0.15: extra.append(extra[0])
        instrs = extra + instrs if rng.random() < 0.5 else instrs + extra
        payer_lam = max(payer_lam, 2**62) if rng.random() < 0.7 else payer_lam
    elif kind == "many":
        n = rng.choice([61, 62, 63, 64, 65, 66])
        keys = [payer, dest] + [key() for _ in range(n - 3)] + [SYSTEM]
        ro_unsigned = rng.choice([1, n - 2])
        instrs = [(len(keys) - 1, [0, 1], struct.pack("<IQ", 2, amount))]
    elif kind == "incinerator":
        keys = [payer, INCINERATOR, SYSTEM]
        if rng.random() < 0.3: put(INCINERATOR, rng.choice([1, rent_min(0)]))
    elif kind == "sysvar":
        keys = [payer, dest, INSTRUCTIONS, SYSTEM]
        ro_unsigned = rng.choice([1, 2])
        instrs = [(3, [0, 1], struct.pack("<IQ", 2, amount)), (3, [0, 2], struct.pack("<IQ", 2, 0))][:rng.choice([1, 2])]
    elif kind == "payer":
        nonce_state = struct.pack("<II", 1, 1) + key() + key() + struct.pack("<Q", 5000)
        payer_data = rng.choice([b"", b"\0", bytes(79), bytes(80), bytes(81), nonce_state, nonce_state + b"\0", nonce_state[:79]])
        payer_owner = rng.choice([SYSTEM, SYSTEM, key()])
        payer_lam = rng.choice([fee + amount + rent_min(len(payer_data)), fee + amount + rent_min(len(payer_data)) - 1,
                                rent_min(len(payer_data)) - 1 + fee, fee])
    elif kind == "dup":
        keys = [payer, dest, rng.choice([payer, dest]), SYSTEM]
    elif kind == "fail":
        instrs = [transfer(0, 1, amount), transfer(0, 1, 2**62)]
        if rng.random() < 0.3: instrs.append((1, [0], b""))       # a program that is no program
    put(payer, payer_lam, payer_data, payer_owner)
    if dest in keys and dest_lam: put(dest, dest_lam)
    version = rng.choice([1, 1, 1, 0])                           # 1 = legacy, 0 = v0
    msg = [(2, 2, encode([(1, 0, nsig), (2, 0, ro_signed), (3, 0, ro_unsigned)]))]
    msg += [(3, 2, k) for k in keys] + [(5, 2, blockhash)]
    for prog, ia, data in instrs:
        msg.append((6, 2, encode([(1, 0, prog), (2, 2, b"".join(bytes([i]) for i in ia)), (3, 2, data)])))
    msg.append((8, 0, version))
    tx = encode([(1, 2, encode(msg))] + [(4, 2, rng.randbytes(64)) for _ in range(nsig)])
    bank = [(f, w, v) for f, w, v in tbank if f != 1]
    bank = [(f, w, feats(v) if f == 7 else v) for f, w, v in bank]
    bank += [(1, 2, encode([(1, 2, h), (2, 0, lps)])) for h, lps in queue]
    sysv = [v for v in sysvars if sub(v, 1) not in accts]
    return encode([(1, 2, tx)] + [(2, 2, a) for a in accts.values()] + [(2, 2, v) for v in sysv] + [(6, 2, encode(bank))])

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
    made = 0; tried = 0
    while made < int(count) and tried < 5 * int(count):
        tried += 1
        try: inp = build(rng, template, feats)
        except (ValueError, IndexError): continue
        sz = ctypes.c_ulong(len(buf))
        if not lib.sol_compat_txn_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp))) or not sz.value:
            continue
        open(os.path.join(dst, f"txn_{seed}_{made:05d}.fix"), "wb").write(
            encode([(1, 2, meta), (2, 2, inp), (3, 2, buf.raw[:sz.value])]))
        made += 1
    print(f"{made} fixtures from {tried} candidates")

if __name__ == "__main__":
    main()
