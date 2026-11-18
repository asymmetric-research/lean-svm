#!/usr/bin/env python3
"""Check the selected transfer and return instructions against the pinned ELF."""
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
start_pc = manifest["transfer_block"]["text_pc"]
expected = [int(w, 16) for w in manifest["transfer_block"]["words"]]
block = [(start_pc + i, word) for i, word in enumerate(expected)]
source = (ROOT / "Svm/Examples/PToken/TransferBlock.lean").read_text()
window = re.search(r"def transferWords[^=]*:=\s*#\[(.*?)\]", source, re.S)
words = [word.strip() for word in window[1].split(",")] if window else []
if not all(re.fullmatch(r"0x[0-9a-fA-F]+", w) for w in words) or [int(w, 16) for w in words] != expected:
    raise SystemExit("FAIL: Lean transferWords differ from manifest")
raw_premises = re.findall(r"p\.text\[(\d+)\]\? = some (0x[0-9a-fA-F]+)", source)
if [(int(i), int(w, 16)) for i, w in raw_premises] != block:
    raise SystemExit("FAIL: manifest PCs or words differ from the Lean transfer block")

tail = [(i, int(w, 16)) for i, w in manifest["transfer_return"]]
source = (ROOT / "Svm/Examples/PToken/TransferExit.lean").read_text()
window = re.search(r"def returnWords[^=]*:=\s*\[(.*?)\]", source, re.S)
pair = r"\(\s*(\d+)\s*,\s*(0x[0-9a-fA-F]+)\s*\)"
if not window or not re.fullmatch(rf"\s*{pair}(?:\s*,\s*{pair})*\s*", window[1]):
    raise SystemExit("FAIL: expected a list of Lean return (PC, word) pairs")
if [(int(i), int(w, 16)) for i, w in re.findall(pair, window[1])] != tail:
    raise SystemExit("FAIL: Lean return PCs or words differ from manifest")

selected = block + tail
offsets = set()
for i, word in selected:
    if i < 0 or (i + 1) * 8 > text[5]:
        raise SystemExit(f"FAIL: instruction PC {i} is outside .text")
    offset = text[4] + 8 * i
    if struct.unpack_from("<Q", data, offset)[0] != word or offset in offsets:
        raise SystemExit(f"FAIL: duplicate PC or word mismatch at PC {i}")
    offsets.add(offset)

# The modeled v0 loader writes call immediates and both halves of text LDDW
# relocations. A relocation starting in the preceding instruction can overlap.
for section in sections:
    if section[1] not in (4, 9):  # SHT_RELA, SHT_REL
        continue
    for off in range(section[4], section[4] + section[5], section[9]):
        target, info = struct.unpack_from("<QQ", data, off)
        kind = info & 0xffffffff
        if kind == 1 or (kind == 8 and text[4] <= target < text[4] + text[5]):
            writes = [(target + 4, 4), (target + 12, 4)]
        elif kind == 8:
            writes = [(target, 8)]
        elif kind == 10:
            writes = [(target + 4, 4)]
        else:
            raise SystemExit(f"FAIL: unsupported ELF relocation type {kind}")
        if any(start < pc_off + 8 and pc_off < start + size
               for start, size in writes for pc_off in offsets):
            raise SystemExit("FAIL: selected instruction overlaps an ELF relocation")
print(f"Pinned ELF matches {len(selected)} transfer and return instructions: {manifest['sha256']}")
print("Full no-loss proof: INCOMPLETE (see manifest open_obligations)")
