"""Compare complete-packet parsing/sanitization, signer keys and per-message verification.

Usage: scripts/test_wire_oracles.sh <firedancer checkout>
"""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from test_wire import BH, KEYS, LEGACY, V0, V1, VECTORS, packet_cases


def boundaries():
    sig = bytes.fromhex(VECTORS[0][1])
    prefix = b"\x02" + sig
    for name, blob in (
        ("scalar-at-order", sig[:32] + (2**252 + 27742317777372353535851937790883648493).to_bytes(32, "little") + sig[64:]),
        ("small-order-R", b"\x01" + bytes(31) + sig[32:]),
        ("noncanonical-R", (2**255 - 19).to_bytes(32, "little") + sig[32:]),
    ):
        yield name, b"\x02" + blob + LEGACY, "signature"
    yield "small-order-key", prefix + LEGACY.replace(KEYS[:32], b"\x01" + bytes(31)), "signature"
    for n in (127, 128):
        short = bytes([127]) if n == 127 else b"\x80\x01"
        yield f"shortvec-{n}", prefix + LEGACY[:-4] + short + bytes(n), "signature"
    for size in (1232, 1233):
        # Replace the final one-byte data length and three bytes of data.
        n = size - len(prefix + LEGACY[:-4]) - 2
        yield f"legacy-mtu-{size}", prefix + LEGACY[:-4] + bytes([128 + n % 128, n // 128]) + bytes(n), (
            "signature" if size == 1232 else "malformed")
    for size in (4096, 4097):
        # v1: one instruction, no config, signatures at the end.
        hdr = b"\x81\x02\x01\x00" + bytes(4) + BH + b"\x01\x02" + KEYS + b"\x01\x00"
        n = size - len(hdr) - 2 - len(sig)
        yield f"v1-mtu-{size}", hdr + struct.pack("<H", n) + bytes(n) + sig, (
            "signature" if size == 4096 else "malformed")
    # The heap size is the last of V1's four config words.
    heap_at = 4 + 4 + len(BH) + 2 + len(KEYS) + 8 + 4 + 4
    assert V1[heap_at:heap_at + 4] == struct.pack("<I", 65536)
    for heap in (32767, 32768, 32769, 262144, 262145):
        raw = V1[:heap_at] + struct.pack("<I", heap) + V1[heap_at + 4:] + sig
        yield f"v1-heap-{heap}", raw, "signature" if heap in (32768, 262144) else "malformed"
    for n in (12, 13):
        keys = b"".join(bytes([j + 1]) * 32 for j in range(n))
        raw = bytes([129, n, 0, 0]) + bytes(4) + BH + bytes([0, n]) + keys + bytes(n * 64)
        yield f"v1-signature-count-{n}", raw, "signature" if n == 12 else "malformed"
    for n in (64, 65):
        yield f"instructions-{n}", prefix + LEGACY[:100] + bytes([n]) + b"\x01\x00\x00"*n, (
            "signature" if n == 64 else "malformed")
        # Agave's v0 wire sanitizer permits up to 256 addresses; runtime locking
        # is a later check. Firedancer and Lean enforce 64 at this boundary.
        m = V0[:-4] + bytes([n-2]) + bytes(range(n-2)) + b"\x00"
        yield f"v0-total-keys-{n}", prefix + m, "signature" if n == 64 else "malformed"
    yield "empty-packet", b"", "malformed"


def observations(command, paths):
    out = subprocess.check_output([*command, *paths], text=True).splitlines()
    assert len(out) == len(paths), (command, len(out), len(paths))
    return out


def main(fd, agave, fixtures):
    cases = [(name, raw, status) for name, raw, status, _ in packet_cases()] + list(boundaries())
    for n in (2, 4, 6):  # public signed packets used by Firedancer's test_txn_parse.c
        name = f"transaction{n}.bin"
        cases.append((name, (Path(fixtures) / name).read_bytes(), "verified"))
    with tempfile.TemporaryDirectory() as tmp:
        paths = [Path(tmp) / name for name, _, _ in cases]
        for path, (_, raw, _) in zip(paths, cases):
            path.write_bytes(raw)
        lean = observations(["lake", "env", "lean", "--run", "scripts/wire_oracle/Observe.lean"], paths)
        for client, oracle in (("Firedancer", fd), ("Agave", agave)):
            actual = observations([oracle], paths)
            for (name, raw, status), model, reference in zip(cases, lean, actual):
                assert model.split()[0] == status, (name, status, model[:80])
                if name == "v0-total-keys-65" and client == "Agave":
                    assert reference == f"signature {raw[129:].hex()} {KEYS.hex()}", name
                else:
                    assert model == reference, f"{client} differs on {name}: Lean {model[:80]}, client {reference[:80]}"
            print(f"{client}: {len(cases)} packet verdicts and all parsed message slices/signer keys checked")
        subprocess.run(["lake", "env", "lean", "--run", "scripts/wire_oracle/BlockErrors.lean",
                        Path(tmp)/"legacy", Path(tmp)/"v0", Path(tmp)/"v0-bad-signer-1"], check=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
