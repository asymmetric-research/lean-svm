#!/usr/bin/env python3
"""Turn dumped block contexts into fixtures by running Firedancer's block harness.

usage: ctx_to_fix.py <firedancer checkout> <dir of .blockctx> <out dir>
"""
import ctypes, os, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from rebaseline import encode

def main():
    fd, src, dst = sys.argv[1:4]
    obj = subprocess.check_output(["make", "--silent", "CC=clang", "objdir"], cwd=fd).decode().strip()
    lib = ctypes.CDLL(os.path.join(fd, obj, "lib", "libfd_exec_sol_compat.so"))
    lib.sol_compat_init(ctypes.c_int(4))
    os.makedirs(dst, exist_ok=True)
    buf = ctypes.create_string_buffer(64 << 20)
    for name in sorted(os.listdir(src)):
        inp = open(os.path.join(src, name), "rb").read()
        path = os.path.join(dst, name + ".fix")
        pid = os.fork()
        if pid == 0:
            sz = ctypes.c_ulong(len(buf))
            ok = lib.sol_compat_block_execute_v1(buf, ctypes.byref(sz), inp, ctypes.c_ulong(len(inp)))
            if ok and sz.value:
                open(path, "wb").write(encode([(2, 2, inp), (3, 2, buf.raw[:sz.value])]))
                os._exit(0)
            os._exit(1)
        _, status = os.waitpid(pid, 0)
        print(name, "ok" if os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0 else f"failed ({status})")

if __name__ == "__main__":
    main()
