#!/usr/bin/env python3
"""Bind the local proof window to the pinned ELF; not a full ELF proof."""
import hashlib
import json
from pathlib import Path
import re
import struct

ROOT = Path(__file__).resolve().parents[2]
manifest = json.loads((ROOT / "examples/p-token/manifest.json").read_text())
artifact = ROOT / "examples/p-token" / manifest["artifact"]
data = artifact.read_bytes()
if hashlib.sha256(data).hexdigest() != manifest["sha256"]:
    raise SystemExit("FAIL: p-token ELF SHA-256 differs from the manifest")
if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<I", data, 48)[0] != 0:
    raise SystemExit("FAIL: expected ELF64 little-endian sBPF v0")
shoff = struct.unpack_from("<Q", data, 40)[0]
stride, count, names_idx = struct.unpack_from("<HHH", data, 58)
sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * stride) for i in range(count)]
names_section = sections[names_idx]
names = data[names_section[4]:names_section[4] + names_section[5]]
named = {names[s[0]:].split(b"\0", 1)[0].decode(): s for s in sections}
text = named[".text"]
pc = manifest["transfer_block"]["text_pc"]
expected = [int(w, 16) for w in manifest["transfer_block"]["words"]]
actual = list(struct.unpack_from("<" + "Q" * len(expected), data, text[4] + pc * 8))
if actual != expected:
    raise SystemExit("FAIL: transfer window differs from manifest")
source = (ROOT / "Svm/Examples/PToken/TransferBlock.lean").read_text()
window = re.search(r"def transferWords[^=]*:=\s*#\[(.*?)\]", source, re.S)
words = [word.strip() for word in window[1].split(",")] if window else []
if not all(re.fullmatch(r"0x[0-9a-fA-F]+", w) for w in words) or [int(w, 16) for w in words] != actual:
    raise SystemExit("FAIL: Lean transferWords differ from pinned ELF")
for s in sections:
    if s[1] == 9:  # SHT_REL: relocation offsets must not touch this window.
        for off in range(s[4], s[4] + s[5], s[9]):
            target = struct.unpack_from("<Q", data, off)[0]
            if text[3] + pc * 8 <= target < text[3] + (pc + len(expected)) * 8:
                raise SystemExit("FAIL: selected instruction has an ELF relocation")
print(f"Pinned ELF and {len(expected)}-instruction transfer window match: {manifest['sha256']}")
print("Full no-loss proof: INCOMPLETE (see manifest open_obligations)")
