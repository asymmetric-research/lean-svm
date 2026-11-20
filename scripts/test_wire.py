#!/usr/bin/env python3
"""Signed packet vectors; optionally exercise admission on a mainnet block dump.

python3 scripts/test_wire.py [path/to/block-459690635.blockctx]
"""
import argparse
import mmap
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin/svm-test"
# libsodium Ed25519, seeds 01*32 and 02*32. Hashes from the reference BLAKE3 C
# implementation on b"solana-tx-message-v1" + message, independent of Lean.
KEYS = bytes.fromhex("8a88e3dd7409f195fd52db2d3cba5d72ca6709bf1d94121bf3748801b40f6f5c8"
                     "139770ea87d175f56a35466c34c7ecccb8d8a91b4ee37a25df60f5b8fc9b394")
BH = bytes(range(32))
LEGACY = b"\x02\x01\x00\x02" + KEYS + BH + b"\x01\x01\x01\x00\x03abc"
V0 = b"\x80" + LEGACY + b"\x01" + BH + b"\x01\x03\x01\x07"
V1 = (b"\x81\x02\x01\x00" + struct.pack("<I", 31) + BH + b"\x02\x02" + KEYS
      + struct.pack("<QIII", 2**35, 50000, 300000, 65536)
      + bytes([1, 1, 2, 0, 1, 0, 1, 0, 0, 65, 66, 67]))
VECTORS = [
    (LEGACY, "542f5525ddf269f31380dfbf409ccda034d5dcc13476f943181f339c81f248f525ff8b4a318597b283975aa778025e7b5050ccd46da0ebc840a12c88a8e6d90e"
             "f3167149b36dd1a924dd7de9af49d0b759622e9cb6e21949e8b846d4ad26d386acba654df3fe422bca66394a4a43073efa87926788df30f6f4ede00d8f713f04",
     "bcd0f9d43f8ff63b5c5ee420750f6f157232d0a786e53206a400304756bf3b9c"),
    (V0, "1d597e919af7b0b9f893919cdacf0933b061ddbb98f0c433a9888923c7213a567727740b96e8cc5c63999cc605d7286f3713bc0297aca8d9167d0b129453f206"
         "2e41f98a4d8b5faf81e36864b60324665b1a16809112f97ec57c7be60e66e5764f43196ce676d6aa8f413941a495f2a9203003c3f224bad3db61857ed96f330c",
     "a60837ac9581c16321c18e78e01b406b6be92a4db8b1afbb859a6e8c3e69b291"),
    (V1, "616de8caf944b7a0a096b5d707350b62bcf263f3d6625da906ae7a86eef97821cf80a143f6dd22af217e8d866cf2ec808bd2165346aaadedf22022a39a340708"
         "192df96516b3db51706005b98bf7fcbb1234955b1fc8d876f1eaab193e7d0e6519414d079c334a0ea8cf6a70e2482b6c35f2d9fc87f67623c9239a3bc0149a04",
     "d2c01d2ac2a0af747864ef435d7977238666fa7db92b3418e60c6a78e4764f5d"),
]


def check(args, error=None):
    p = subprocess.run([BIN, *args], capture_output=True, text=True)
    if error is None:
        assert p.returncode == 0, (args, p.stderr)
    else:
        assert p.returncode != 0 and error in p.stderr, (args, p.stdout, p.stderr, error)
    return p.stdout.strip()


def packet_cases():
    """Named, fixed wire regressions shared by the CLI and differential tests."""
    for version, (m, sig_hex, expected) in zip(("legacy", "v0", "v1"), VECTORS):
        sigs = bytes.fromhex(sig_hex)

        def packet(s, msg):
            return msg + s if m == V1 else b"\x02" + s + msg

        yield version, packet(sigs, m), "verified", expected
        for off in (0, 64):
            bad = bytearray(sigs)
            bad[off] ^= 1
            yield f"{version}-bad-signer-{off//64}", packet(bad, m), "signature", None
        yield version+"-swapped", packet(sigs[64:] + sigs[:64], m), "signature", None
        yield version+"-changed-message", packet(sigs, m.replace(BH, BH[::-1], 1)), "signature", None
        yield version+"-truncated", packet(sigs, m)[:-1], "malformed", None
        yield version+"-trailing", packet(sigs, m) + b"\0", "malformed", None
    sigs = bytes.fromhex(VECTORS[0][1])
    for i, bad in enumerate((LEGACY.replace(b"\x02", b"\x01", 1),  # count disagrees
                LEGACY[:3] + b"\x82\x00" + LEGACY[4:],  # nonminimal short-vec
                LEGACY[:3] + b"\xff\xff\x04" + LEGACY[4:],  # overflows u16
                LEGACY[:1] + b"\x02" + LEGACY[2:],  # read-only fee payer
                LEGACY[:3] + b"\x01" + KEYS[:32] + LEGACY[68:],  # missing signer key
                LEGACY[:-7] + b"\x00" + LEGACY[-6:],  # fee payer as program id
                LEGACY[:-5] + b"\x02" + LEGACY[-4:],  # account index out of bounds
                b"\x82" + LEGACY, V0[:-4] + b"\x00\x00")):  # unknown version, empty lookup
        yield f"malformed-header-or-index-{i}", b"\x02" + sigs + bad, "malformed", None
    yield "v1-invalid-mask", V1[:4] + b"\x01" + V1[5:] + sigs, "malformed", None
    yield "zero-signatures", b"\x00", "malformed", None


def vectors(path):
    errors = {"malformed": "malformed wire transaction", "signature": "invalid transaction signature"}
    for name, raw, status, digest in packet_cases():
        path.write_bytes(raw)
        out = check(["wire", path], errors.get(status))
        if digest is not None:
            assert out == digest, name
    print("Signed legacy, v0 and v1 vectors, independent hashes and rejection cases passed")


def replay(ctx, temp):
    # The valid run must match the dump's bank hash. Corrupt *only* the
    # second signature of a real multisigner, preserving the transaction ID.
    ctx = ctx.absolute()
    (temp / ctx.name).symlink_to(ctx)
    footer = ctx.with_suffix(".footer")
    (temp / footer.name).symlink_to(footer)
    dest = temp / ctx.with_suffix(".wire").name
    data = bytearray(ctx.with_suffix(".wire").read_bytes())
    dest.write_bytes(data)
    check(["mainnet", temp])
    pos = 8
    while pos < len(data):
        n, = struct.unpack_from("<H", data, pos)
        pos += 2
        v1 = data[pos] == 129
        count = data[pos + int(v1)]
        if count >= 2:
            offset = (pos + n - 64 * count if v1 else pos + 1) + 64
            data[offset] ^= 1
            dest.write_bytes(data)
            check(["mainnet", temp], "invalid transaction signature")
            check(["mainnet-chain", temp], "invalid transaction signature")
            data[offset] ^= 1
            dest.write_bytes(data)
            # Change only the redundant protobuf signature; an intact sidecar
            # must not conceal corruption in the historical representation.
            copy = temp / ctx.name
            copy.unlink()
            shutil.copyfile(ctx, copy)
            with copy.open("r+b") as f, mmap.mmap(f.fileno(), 0) as buf:
                where = buf.find(data[offset:offset + 64])
                assert where >= 0
                buf[where] ^= 1
            check(["mainnet", temp], "wire and block context disagree")
            break
        pos += n
    else:
        raise AssertionError("choose a block with a multisigner")
    dest.unlink()
    check(["mainnet", temp], "missing ")
    print(f"{ctx.stem}: bank hash matched; corrupted second signature rejected in block and chain replay")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("blockctx", nargs="?", type=Path)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        vectors(Path(tmp) / "packet")
        if args.blockctx:
            replay(args.blockctx, Path(tmp))
