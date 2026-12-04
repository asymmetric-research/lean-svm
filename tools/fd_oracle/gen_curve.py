#!/usr/bin/env python3
"""Generate elliptic curve syscall fixtures with Firedancer as oracle.

usage: gen_curve.py <firedancer checkout> <template syscall .fix> <out dir> <count> <seed> [[~]feature ...]

The public fixtures for the curve syscalls rarely hit the edges of the
point encodings.  This generator calls `sol_alt_bn128_group_op`,
`sol_alt_bn128_compression`, `sol_curve_validate_point`,
`sol_curve_group_op`, `sol_curve_decompress` and
`sol_curve_multiscalar_mul` with inputs built for those edges: points that
are on a curve but outside the prime-order subgroup, the BLS12-381 G1 points
with `x = 0` (which `blst` refuses to decode), coordinates of `p` or
more, every combination of the encoding's flag bits, encodings of the point
at infinity with stray bits, scalars at and above the group order, inputs
one byte too short or too long, both byte orders.

With GEN_CURVE_KINDS=p256 it builds secp256r1 calls instead (curve id 7,
bit 7 for big endian): points at infinity, off the curve or with a
coordinate of p or more, doublings and inverses, compressed points with
every tag and x without a square root, scalars at and above the group
order, and multiscalar multiplications of up to 10 points.  Pass
`~secp256r1_syscall_enabled` so that about half run without the gate.
"""
import ctypes, os, random, struct, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from fixture_features import fields, sub
from rebaseline import encode, edit, feature_edit

HEAP = 0x300000000

class Fp:
    """A prime field with p = 3 mod 4."""
    def __init__(self, p): self.p = p
    def sqrt(self, a):
        x = pow(a, (self.p + 1) // 4, self.p)
        return x if x * x % self.p == a % self.p else None

class Curve:
    """y^2 = x^3 + b over Fp or Fp2 = Fp[i]/(i^2+1); points are (x, y) or None."""
    def __init__(self, p, b, ext): self.p, self.b, self.ext = p, b, ext
    def add_(self, a, b): return tuple((x + y) % self.p for x, y in zip(a, b)) if self.ext else (a + b) % self.p
    def sub_(self, a, b): return tuple((x - y) % self.p for x, y in zip(a, b)) if self.ext else (a - b) % self.p
    def mul_(self, a, b):
        p = self.p
        if not self.ext: return a * b % p
        return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)
    def inv_(self, a):
        p = self.p
        if not self.ext: return pow(a, p - 2, p)
        n = pow(a[0] * a[0] + a[1] * a[1], p - 2, p)
        return (a[0] * n % p, -a[1] * n % p)
    def sqrt_(self, a):
        f = Fp(self.p); p = self.p
        if not self.ext: return f.sqrt(a)
        if a[1] == 0:
            x = f.sqrt(a[0])
            if x is not None: return (x, 0)
            y = f.sqrt(-a[0] % p)
            return None if y is None else (0, y)
        alpha = f.sqrt((a[0] * a[0] + a[1] * a[1]) % p)
        if alpha is None: return None
        half = pow(2, p - 2, p)
        delta = (alpha + a[0]) * half % p
        x = f.sqrt(delta)
        if x is None: x = f.sqrt((delta - alpha) % p)
        if x is None or x == 0: return None
        return (x, a[1] * pow(x, p - 2, p) * half % p)
    def rhs(self, x): return self.add_(self.mul_(self.mul_(x, x), x), self.b)
    def rand_point(self, rng):
        while True:
            x = (rng.randrange(self.p), rng.randrange(self.p)) if self.ext else rng.randrange(self.p)
            y = self.sqrt_(self.rhs(x))
            if y is not None: return (x, y)
    def add(self, P, Q):
        if P is None: return Q
        if Q is None: return P
        zero = (0, 0) if self.ext else 0
        if P[0] == Q[0]:
            if P[1] != Q[1] or P[1] == zero: return None
            three = (3, 0) if self.ext else 3; two = (2, 0) if self.ext else 2
            l = self.mul_(self.mul_(three, self.mul_(P[0], P[0])), self.inv_(self.mul_(two, P[1])))
        else:
            l = self.mul_(self.sub_(Q[1], P[1]), self.inv_(self.sub_(Q[0], P[0])))
        x = self.sub_(self.sub_(self.mul_(l, l), P[0]), Q[0])
        return (x, self.sub_(self.mul_(l, self.sub_(P[0], x)), P[1]))
    def mul(self, k, P):
        R = None
        while k:
            if k & 1: R = self.add(R, P)
            P = self.add(P, P); k >>= 1
        return R

BN_P = 21888242871839275222246405745257275088696311157297823662689037894645226208583
BN_R = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BLS_P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
BLS_R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
BN1 = Curve(BN_P, 3, False)
_xi_inv = Curve(BN_P, None, True).inv_((9, 1))
BN2 = Curve(BN_P, (3 * _xi_inv[0] % BN_P, 3 * _xi_inv[1] % BN_P), True)
BLS1 = Curve(BLS_P, 4, False)
BLS2 = Curve(BLS_P, (4, 4), True)
# Cofactors: multiplying a curve point by one gives a point of the subgroup.
BLS1_H = 0x396c8c005555e1568c00aaab0000aaab
BN2_H = 21888242871839275222246405745257275088844257914179612981679871602714643921549
_z = -0xd201000000010000
BLS2_H = (_z**8 - 4 * _z**7 + 5 * _z**6 - 4 * _z**4 + 6 * _z**3 - 4 * _z**2 - 4 * _z + 13) // 9

def subgroup_point(rng, curve, h):
    while True:
        P = curve.mul(h, curve.rand_point(rng))
        if P is not None: return P

def coord(rng, v, n, p, be):
    """A coordinate, sometimes replaced by an out-of-range or edge value."""
    r = rng.random()
    if r < 0.04: v = p
    elif r < 0.07: v = p + rng.randrange(1, 1000)
    elif r < 0.09: v = 2 ** (8 * n) - 1
    elif r < 0.11: v = 0
    return v.to_bytes(n, "big" if be else "little")

def enc_point(rng, P, curve, n, be, bn):
    """Uncompressed encoding with the given byte order; BN254 puts the
    imaginary part first only in big endian, BLS12-381 reverses each
    coordinate as a whole."""
    p = curve.p
    if P is None:
        size = (4 if curve.ext else 2) * n
        return bytes(size) if bn else (bytes([0x40]) + bytes(size - 1) if be else bytes(n * (2 if curve.ext else 1) - 1) + b"\x40" + bytes(n * (2 if curve.ext else 1)))
    out = b""
    for c in P:
        if curve.ext:
            parts = [coord(rng, c[1], n, p, True), coord(rng, c[0], n, p, True)]
            blob = parts[0] + parts[1]
            out += blob if be else blob[::-1]
        else:
            out += coord(rng, c, n, p, be)
    return out

def flag_bits(rng, b, be, size):
    """Set flag bits in the top byte of the coordinate that carries them."""
    if rng.random() < 0.75: return b
    b = bytearray(b)
    i = rng.choice([0, size]) if be else rng.choice([size - 1, 2 * size - 1])
    if i < len(b): b[i] |= rng.choice([0x20, 0x40, 0x80, 0xc0, 0xa0, 0x60, 0xe0])
    return bytes(b)

def pick_point(rng, curve, h, n):
    r = rng.random()
    if r < 0.08: return None
    if r < 0.12 and curve is BLS1: return (0, rng.choice([2, curve.p - 2]))   # on the curve, x = 0
    if r < 0.3 and h != 1: return curve.rand_point(rng)          # on the curve, outside the subgroup
    if r < 0.38:
        x = (rng.randrange(curve.p), rng.randrange(curve.p)) if curve.ext else rng.randrange(curve.p)
        return (x, x)                                              # almost surely not on the curve
    return subgroup_point(rng, curve, h)

def scalar(rng, order, be):
    v = rng.choice([0, 1, 2, order - 1, order, order + 1, 2**255, 2**256 - 1, rng.randrange(order), rng.randrange(order)])
    return v.to_bytes(32, "big" if be else "little")

# secp256r1: y^2 = x^3 - 3x + b
P256_P = 2**256 - 2**224 + 2**192 + 2**96 - 1
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_G = (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
          0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)

def p256_rhs(x): return (x * x * x - 3 * x + P256_B) % P256_P

def p256_add(P, Q):
    p = P256_P
    if P is None: return Q
    if Q is None: return P
    if P[0] == Q[0] and (P[1] + Q[1]) % p == 0: return None
    if P == Q: m = (3 * P[0] * P[0] - 3) * pow(2 * P[1], p - 2, p) % p
    else: m = (Q[1] - P[1]) * pow(Q[0] - P[0], p - 2, p) % p
    x = (m * m - P[0] - Q[0]) % p
    return (x, (m * (P[0] - x) - P[1]) % p)

def p256_mul(k, P):
    R = None
    while k:
        if k & 1: R = p256_add(R, P)
        P = p256_add(P, P); k >>= 1
    return R

def p256_small_x(rng):
    """A curve point with x below 2^200, so that x + p still fits in 32
    bytes: an encoding that is the point modulo p but not canonical."""
    while True:
        x = rng.randrange(2**200); rhs = p256_rhs(x)
        y = pow(rhs, (P256_P + 1) // 4, P256_P)
        if y * y % P256_P == rhs: return (x, y)

def p256_enc(P, be):
    if P is None: return bytes(64)
    o = "big" if be else "little"
    return P[0].to_bytes(32, o) + P[1].to_bytes(32, o)

def p256_raw(x, y, be):
    o = "big" if be else "little"
    return x.to_bytes(32, o) + y.to_bytes(32, o)

def p256_pick(rng, be):
    """A point encoding, mostly valid, with the edges of the format."""
    r = rng.random(); p = P256_P
    if r < 0.55: return p256_enc(p256_mul(rng.randrange(1, P256_N), P256_G), be)
    if r < 0.62: return bytes(64)                                    # infinity
    if r < 0.66: return p256_enc(P256_G, be)
    Q = p256_mul(rng.randrange(1, P256_N), P256_G)
    if r < 0.74: return p256_raw(Q[0], (Q[1] + 1) % p, be)           # off the curve
    if r < 0.77: S = p256_small_x(rng); return p256_raw(S[0] + p, S[1], be)    # x + p of a point
    if r < 0.80: return p256_raw(p, Q[1], be)                        # x = p
    if r < 0.84: return p256_raw(Q[0], Q[1] + p if Q[1] + p < 2**256 else p, be)   # y >= p
    if r < 0.88: return p256_raw(0, rng.choice([1, Q[1]]), be)       # x = 0
    if r < 0.92: return p256_raw(rng.choice([1, Q[0]]), 0, be)       # y = 0
    return rng.randbytes(64)

def p256_compressed(rng, be):
    r = rng.random(); p = P256_P
    Q = p256_mul(rng.randrange(1, P256_N), P256_G)
    if r < 0.6: x = Q[0]
    elif r < 0.75:
        x = rng.randrange(p)
        while pow(p256_rhs(x), (p - 1) // 2, p) == 1: x = rng.randrange(p)   # no square root
    elif r < 0.80: x = p256_small_x(rng)[0] + p                      # x + p of a point
    elif r < 0.85: x = rng.choice([p, p + 1, 2**256 - 1])
    elif r < 0.9: x = 0
    else: x = rng.randrange(2**256)
    tag = rng.choice([2, 3, 2, 3, 2 + Q[1] % 2, 0, 1, 4, 0x82, 0xff])
    return bytes([tag]) + x.to_bytes(32, "big" if be else "little")

def build_p256(rng, alloc, be):
    cid = 7 | (0x80 if be else 0)
    kind = rng.choice(["val", "dec", "op", "op", "op", "msm"])
    if kind == "val":
        return b"sol_curve_validate_point", [cid, alloc(p256_pick(rng, be)), 0, 0, 0]
    if kind == "dec":
        return b"sol_curve_decompress", [cid, alloc(p256_compressed(rng, be)), alloc(bytes(64)), 0, 0]
    if kind == "op":
        op = rng.choice([0, 1, 2, 2, 3])
        right = p256_pick(rng, be)
        if op == 2: left = scalar(rng, P256_N, be)
        else:
            r = rng.random()
            if r < 0.15: left = right                                # doubling, or P - P
            elif r < 0.25 and right != bytes(64):                    # P + (-P)
                o = "big" if be else "little"
                x = int.from_bytes(right[:32], o); y = int.from_bytes(right[32:], o)
                left = p256_raw(x, (P256_P - y) % P256_P if y < P256_P else y, be)
            else: left = p256_pick(rng, be)
        return b"sol_curve_group_op", [cid, op, alloc(left), alloc(right), alloc(bytes(64))]
    cnt = rng.choice([0, 1, 2, 3, 10])
    scalars = b"".join(scalar(rng, P256_N, be) for _ in range(cnt))
    points = b"".join(p256_pick(rng, be) for _ in range(cnt))
    n = cnt if rng.random() < 0.9 else rng.choice([513, 512])
    return b"sol_curve_multiscalar_mul", [cid, alloc(scalars), alloc(points), n, alloc(bytes(64))]

def build(rng, template, feats):
    tin = sub(template, 2)
    ictx = edit(sub(tin, 2), [10], feats)
    heap = bytearray(16)
    def alloc(data):
        addr = HEAP + len(heap); heap.extend(data); return addr
    kind = "p256" if os.environ.get("GEN_CURVE_KINDS") == "p256" else \
        rng.choice(["bn_g1", "bn_g1", "bn_g2", "bn_pair", "bn_comp", "bls_op", "bls_op", "bls_val", "bls_dec", "msm"])
    be = rng.random() < 0.5
    regs = [0, 0, 0, 0, 0]
    if kind == "p256":
        name, regs = build_p256(rng, alloc, be)
    elif kind.startswith("bn"):
        le_flag = 0 if be else 0x80
        g1 = lambda: flag_bits(rng, enc_point(rng, pick_point(rng, BN1, 1, 32), BN1, 32, be, True), be, 32)
        g2 = lambda: flag_bits(rng, enc_point(rng, pick_point(rng, BN2, BN2_H, 32), BN2, 32, be, True), be, 64)
        if kind == "bn_g1":
            op = rng.choice([0, 2, 1])
            data = g1() + (g1() if op != 2 else scalar(rng, BN_R, be))
        elif kind == "bn_g2":
            op = rng.choice([4, 6, 5])
            data = g2() + (g2() if op != 6 else scalar(rng, BN_R, be))
        elif kind == "bn_pair":
            op = 3
            data = b"".join(g1() + g2() for _ in range(rng.choice([0, 1, 1, 2])))
        else:
            op = rng.choice([0, 1, 2, 3])
            src = g1() if op < 2 else g2()
            if op in (1, 3):                                      # decompress: x with flags
                half = src[:len(src) // 2]
                src = flag_bits(rng, half + half, be, len(half))[:len(half)]
        r = rng.random()
        if r < 0.12: data = (data if kind != "bn_comp" else src)[:-rng.choice([1, 32])]
        elif r < 0.2: data = (data if kind != "bn_comp" else src) + bytes(rng.choice([1, 32]))
        elif kind == "bn_comp": data = src
        name = b"sol_alt_bn128_compression" if kind == "bn_comp" else b"sol_alt_bn128_group_op"
        in_va = alloc(data); out_va = alloc(bytes(256))
        regs = [op | le_flag, in_va, len(data), out_va, 0]
    elif kind.startswith("bls"):
        g = rng.choice([1, 2])
        curve, h, n = (BLS1, BLS1_H, 48) if g == 1 else (BLS2, BLS2_H, 48)
        cid = (5 if g == 1 else 6) | (0x80 if be else 0)
        csz = n * (1 if g == 1 else 2)
        pt = lambda: flag_bits(rng, enc_point(rng, pick_point(rng, curve, h, n), curve, n, be, False), be, csz)
        if kind == "bls_val":
            name = b"sol_curve_validate_point"; regs = [cid, alloc(pt()), 0, 0, 0]
        elif kind == "bls_dec":
            name = b"sol_curve_decompress"
            P = pick_point(rng, curve, h, n)
            if P is None:
                c = bytearray(csz); c[0] = rng.choice([0xc0, 0xc0, 0xe0, 0x40, 0xc1])
                if rng.random() < 0.2: c[-1] = 1
            else:
                big = (P[1][1] if P[1][1] else P[1][0]) > (curve.p - 1) // 2 if curve.ext else P[1] > (curve.p - 1) // 2
                x = enc_point(rng, (P[0], P[0]), curve, n, True, False)[:csz]
                c = bytearray(x); c[0] |= 0x80 | (0x20 if big != (rng.random() < 0.1) else 0)
                if rng.random() < 0.08: c[0] &= 0x7f
                if rng.random() < 0.05: c[0] |= 0x40
            c = bytes(c) if be else bytes(c)[::-1]
            regs = [cid, alloc(c), alloc(bytes(2 * csz)), 0, 0]
        else:
            name = b"sol_curve_group_op"; op = rng.choice([0, 1, 2, 2, 3])
            left = pt() if op != 2 else scalar(rng, BLS_R, be)
            regs = [cid, op, alloc(left), alloc(pt()), alloc(bytes(2 * csz))]
    else:
        name = b"sol_curve_multiscalar_mul"
        L = 2**252 + 27742317777372353535851937790883648493
        cid = rng.choice([0, 1])
        base = bytes.fromhex("5866666666666666666666666666666666666666666666666666666666666666") if cid == 0 else \
            bytes.fromhex("e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76")
        cnt = rng.choice([0, 1, 2, 3, 20])
        scalars = b"".join(rng.choice([0, 1, L - 1, L, L + 1, 2**255, rng.randrange(L), rng.randrange(L)]).to_bytes(32, "little")
                           for _ in range(cnt))
        points = b"".join(base if rng.random() < 0.85 else rng.randbytes(32) for _ in range(cnt))
        regs = [cid, alloc(scalars), alloc(points), cnt if rng.random() < 0.9 else rng.choice([513, 512]), alloc(bytes(32))]
    cu = rng.choice([10**7] * 9 + [100, 5000])
    vm = encode([(1, 0, 256 * 1024)] + [(7 + i, 0, v) for i, v in enumerate(regs)] + [(24, 0, 0)])
    ictx = encode([(f, w, cu if f == 6 else v) for f, w, v in fields(ictx)])
    inv = encode([(1, 2, name), (2, 2, bytes(heap))])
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
    made = 0; tried = 0
    while made < int(count) and tried < 5 * int(count):
        tried += 1
        try: inp = build(rng, template, feats)
        except (ValueError, OverflowError): continue
        sz = ctypes.c_ulong(len(buf))
        if not lib.sol_compat_vm_syscall_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp))):
            continue
        open(os.path.join(dst, f"curve_{seed}_{made:05d}.fix"), "wb").write(
            encode([(1, 2, meta), (2, 2, inp), (3, 2, buf.raw[:sz.value])]))
        made += 1
    print(f"{made} fixtures from {tried} candidates")

if __name__ == "__main__":
    main()
