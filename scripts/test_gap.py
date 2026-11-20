"""Build a minimal caller with the fixture assembler and exercise the full bank path."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools/fd_oracle"))
from gen_prog import Asm, SYMS, elf

# Invoke the program named by the first serialized account; no metas, data,
# signers or infos. The same caller image is used for both tests.
a = Asm()
a.add(1, 16)  # input count + aligned account header => program key
a.stxdw(10, -40, 1)
a.movr(1, 10)
a.add(1, -40)
for r in range(2, 6):
    a.mov(r, 0)
a.call("sol_invoke_signed_c")
a.exit()
with tempfile.TemporaryDirectory() as d:
    caller = pathlib.Path(d) / "caller.so"
    caller.write_bytes(elf(a))
    SYMS.append("sol_get_epoch_stake")
    query = Asm()
    query.mov(1, 0)
    query.call("sol_get_epoch_stake")
    query.exit()
    callee = pathlib.Path(d) / "epoch.so"
    callee.write_bytes(elf(query))
    subprocess.run(["lake", "env", "lean", "--run", "scripts/Gap.lean", str(caller), str(callee)],
                   cwd=ROOT, check=True)
