#!/usr/bin/env python3
"""Generate sol_big_mod_exp fixtures using Firedancer's syscall harness.

usage: gen_big_mod_exp.py <firedancer> <template syscall .fix> <out dir> [count=1000] [seed=1]

Always includes deterministic arithmetic, cost, memory, aliasing and error
precedence cases, followed by `count` random cases. Uses the mainnet feature
set plus enable_big_mod_exp_syscall. Fails if any oracle call produces no
effects, so missing syscall support cannot silently remove test coverage.
"""
import ctypes
import os
from pathlib import Path
import random
import struct
import subprocess
import sys

from rebaseline import edit, encode, feature_edit, fields
from fixture_features import sub

HEAP = 0x300000000
HEAP_SIZE = 8192
OFFSETS = (1024, 2048, 3072)


def le(value, size):
    return value.to_bytes(size, "little")


def cases(rng, count):
    # Values and encodings at both arithmetic and metering boundaries.
    yield "simple", {}
    for size in (0, 1, 7, 8, 9, 31, 32, 33, 39, 40, 63, 64, 65, 256, 511, 512):
        for value in (0, 1, 2):
            if size == 0 and value:
                continue
            yield f"exponent_{size}_{value}", {"exp": le(value, size)}
    for bit in (7, 8, 63, 64, 127, 128, 255, 256, 511, 512, 4095):
        yield f"exponent_bit_{bit}", {"exp": le(1 << bit, bit // 8 + 1)}
    for size in (1, 7, 8, 9, 31, 32, 33, 255, 256, 257, 511, 512):
        for value in (0, 1, 2, 65537):
            yield f"width_{size}_{value}", {
                "base": bytes([0xa5]) * size, "mod": bytes([0xff]) * size,
                "exp": le(value, 3)}
        yield f"base_width_{size}", {"base": bytes([0xff]) * size}
        yield f"modulus_width_{size}", {"mod": le(7, size)}
    yield "maximum_dense", {"base": bytes([0xa5]) * 512,
                            "exp": bytes([0xff]) * 512, "mod": bytes([0xff]) * 512}
    yield "base_above_modulus", {"base": le(2**2048 + 5, 512), "exp": b"\x01",
                                "mod": le(2**2048 - 1, 512)}
    yield "empty_base", {"base": b"", "ptrs": {0: 0}}
    yield "empty_base_and_exponent", {"base": b"", "exp": b"", "ptrs": {0: 0, 1: 0}}
    yield "empty_exponent", {"exp": b"", "ptrs": {1: 0}, "mod": le(7, 32)}
    for modulus in (b"", b"\0", b"\x01", b"\x02", b"\x08", le(1, 512), le(256, 512)):
        for bad_output in (False, True):
            yield f"bad_modulus_{len(modulus)}_{modulus.hex()[:8]}_{bad_output}", {
                "mod": modulus, "out": 0 if bad_output else HEAP + 4096}
    for operand in range(3):
        for size in (513, 2**64 - 1):
            yield f"oversized_{operand}_{size}", {"lens": {operand: size}, "ptrs": {1: 0}}
        for ptr in (0, HEAP + HEAP_SIZE, HEAP + HEAP_SIZE - 1, 2**64 - 1):
            for cu in (50, 10**7):
                yield f"bad_pointer_{operand}_{ptr}_{cu}", {
                    "ptrs": {operand: ptr}, "lens": {operand: 2}, "cu": cu}
    for addr in (0, HEAP + HEAP_SIZE - 47, 2**64 - 1):
        yield f"bad_params_{addr}", {"params": addr}
    yield "misaligned_params", {"params": HEAP + 17}
    for out in (0, 0x100000000, HEAP + HEAP_SIZE, HEAP + HEAP_SIZE - 1, 2**64 - 1):
        yield f"bad_output_{out}", {"out": out, "mod": le(7, 2)}
    for offset in (*OFFSETS, 16):
        for delta in (0, 1):
            yield f"alias_{offset}_{delta}", {"out": HEAP + offset + delta,
                "base": le(123456789, 32), "exp": le(257, 32), "mod": le(65537, 32)}
    # Exactly enough CU and one below, including the flat-cost boundary.
    for cu in (0, 49, 50, 51, 52, 578, 579, 580):
        for exp in (b"\x01", b"\x02"):
            yield f"budget_{cu}_{exp.hex()}", {"cu": cu, "exp": exp}
        yield f"budget_bad_params_{cu}", {"cu": cu, "params": 0}
    sizes = (0, 1, 2, 7, 8, 9, 31, 32, 33, 39, 40, 63, 64, 65, 128, 256, 511, 512)
    for i in range(count):
        base, exp, mod = (rng.randbytes(rng.choice(sizes)) for _ in range(3))
        if rng.random() < 0.5 and exp:
            exp = le(rng.choice((0, 1, 2, 3, 127)), len(exp))
        if mod and rng.random() < 0.8:
            mod = bytes([mod[0] | 3]) + mod[1:]
        c = {"base": base, "exp": exp, "mod": mod,
             "cu": rng.choice((10**7, 10**7, 10**7, 50, 1000, 1_400_000))}
        if rng.random() < 0.15:
            c["out"] = HEAP + rng.choice(OFFSETS) + rng.randrange(2)
        if rng.random() < 0.1:
            c["ptrs"] = {rng.randrange(3): 0}
        yield f"random_{i:05d}", c


def build(template, feats, c):
    ictx = edit(sub(sub(template, 2), 2), [10], feats)
    ictx = encode([(f, w, v) for f, w, v in fields(ictx) if f != 6]
                  + [(6, 0, c.get("cu", 10**7))])
    heap = bytearray([0xcc]) * HEAP_SIZE
    operands = (c.get("base", b"\x05"), c.get("exp", b"\x02"), c.get("mod", b"\x07"))
    params = []
    for i, (offset, data) in enumerate(zip(OFFSETS, operands)):
        heap[offset:offset + len(data)] = data
        params.extend((c.get("ptrs", {}).get(i, HEAP + offset),
                       c.get("lens", {}).get(i, len(data))))
    params_addr = c.get("params", HEAP + 16)
    if HEAP <= params_addr <= HEAP + HEAP_SIZE - 48:
        struct.pack_into("<6Q", heap, params_addr - HEAP, *params)
    vm = encode([(1, 0, HEAP_SIZE), (2, 2, bytes(512)), (6, 0, 123),
                 (7, 0, params_addr), (8, 0, c.get("out", HEAP + 4096)), (24, 0, 0)])
    inv = encode([(1, 2, b"sol_big_mod_exp"), (2, 2, bytes(heap))])
    return encode([(1, 2, vm), (2, 2, ictx), (3, 2, inv)])


def main():
    fd, tpl, dst = sys.argv[1:4]
    count = int(sys.argv[4]) if len(sys.argv) > 4 else 1000
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    obj = subprocess.check_output(["make", "--silent", "CC=clang", "objdir"], cwd=fd).decode().strip()
    lib = ctypes.CDLL(os.path.join(fd, obj, "lib", "libfd_exec_sol_compat.so"))
    lib.sol_compat_init(ctypes.c_int(4))
    template = Path(tpl).read_bytes()
    meta = next((v for f, w, v in fields(template) if f == 1), b"")
    feats = feature_edit(fd, ["=mainnet", "enable_big_mod_exp_syscall"])
    Path(dst).mkdir(parents=True, exist_ok=True)
    buf = ctypes.create_string_buffer(16 << 20)
    made = 0
    for i, (name, c) in enumerate(cases(random.Random(seed), count)):
        inp = build(template, feats, c)
        sz = ctypes.c_ulong(len(buf))
        if not lib.sol_compat_vm_syscall_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp))):
            raise RuntimeError(f"oracle produced no effects: {name}")
        out = buf.raw[:sz.value]
        if i == 0 and any(f == 1 and v != 0 for f, _, v in fields(out)):
            raise RuntimeError("oracle failed 5^2 mod 7; check big_mod_exp build support")
        Path(dst, f"big_mod_exp_{seed}_{i:05d}_{name}.fix").write_bytes(
            encode([(1, 2, meta), (2, 2, inp), (3, 2, out)]))
        made += 1
    print(f"{made} fixtures ({made - count} deterministic, {count} random), seed {seed}")


if __name__ == "__main__":
    main()
