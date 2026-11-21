#!/usr/bin/env python3
"""Regenerate the sBPF programs used by `Svm/Test/Gap.lean`.

usage: gen_gap_programs.py [out dir]   (default: Svm/Test/data/gap)

caller.so invokes the program named by its first serialized account; epoch.so
calls sol_get_epoch_stake. Both use the fixture assembler in tools/fd_oracle.
"""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools/fd_oracle"))
from gen_prog import Asm, SYMS, elf

out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "Svm/Test/data/gap"
out.mkdir(parents=True, exist_ok=True)

# Invoke the program named by the first serialized account; no metas, data,
# signers or infos.
a = Asm()
a.add(1, 16)  # input count + aligned account header => program key
a.stxdw(10, -40, 1)
a.movr(1, 10)
a.add(1, -40)
for r in range(2, 6):
    a.mov(r, 0)
a.call("sol_invoke_signed_c")
a.exit()
(out / "caller.so").write_bytes(elf(a))

# The caller's symbol table must not include this syscall.
SYMS.append("sol_get_epoch_stake")
query = Asm()
query.mov(1, 0)
query.call("sol_get_epoch_stake")
query.exit()
(out / "epoch.so").write_bytes(elf(query))
