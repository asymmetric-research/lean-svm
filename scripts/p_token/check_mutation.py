#!/usr/bin/env python3
"""Require the regression suite to detect a broken destination credit."""
import json
from pathlib import Path
import struct
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
manifest = json.loads((root / "examples/p-token/manifest.json").read_text())
data = bytearray((root / "examples/p-token" / manifest["artifact"]).read_bytes())
shoff = struct.unpack_from("<Q", data, 40)[0]
stride, count, names_idx = struct.unpack_from("<HHH", data, 58)
sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * stride) for i in range(count)]
ns = sections[names_idx]
names = data[ns[4]:ns[4] + ns[5]]
text = next(s for s in sections if names[s[0]:].split(b"\0", 1)[0] == b".text")
offset = text[4] + (manifest["transfer_block"]["text_pc"] + 3) * 8
if data[offset] != 0x0F:
    raise SystemExit("FAIL: expected ADD64 register at the destination credit")
data[offset] = 0x1F  # SUB64: a real token-loss mutation, still valid sBPF.
with tempfile.TemporaryDirectory(prefix="p-token-mutation-") as tmp:
    artifact = Path(tmp) / "mutated.so"
    artifact.write_bytes(data)
    result = subprocess.run([root / ".lake/build/bin/p-token-check", artifact],
                            cwd=root, text=True, capture_output=True, check=False)
    failures = [line for line in result.stdout.splitlines() if line.startswith("FAIL ")]
    detected = any("transfer/false/10/20/4: account 2:" in line for line in failures)
    if result.returncode != 1 or not detected:
        raise SystemExit("FAIL: mutation was not detected as an incorrect transfer credit\n"
                         + result.stdout + result.stderr)
    print(f"Mutation detected: replacing destination ADD with SUB fails {len(failures)} cases")
