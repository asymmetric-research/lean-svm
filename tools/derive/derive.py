#!/usr/bin/env python3
"""Write the `derive_inv` lines for the programs of a spec file, and keep the ones that hold.

    derive.py SPEC.lean OUT.lean --header FILE [--command derive_inv]

For every `def` of SPEC.lean, in order and in the same namespaces, OUT.lean
gets a line `<command> <name>` (`derive_inv`, `derive_ro`, ...), after the
header copied from FILE (imports, instances, hand-written lemmas).  OUT.lean
is then compiled with `lake env lean`; lines for definitions that are not
programs (constants, pure functions) are dropped, and the compilation is
repeated until only real failures remain, which are printed.  A failing
line usually needs a hand-written lemma for a step of the program, placed
before it.  Fix failures in order: Lean still adds a failed lemma (proved
by `sorry`), so later lines may succeed only because of an earlier failure.

Run from the repository root.
"""
import argparse, os, re, subprocess, sys

NOT_A_PROGRAM = re.compile(r":(\d+):\d+: error(?:\([^)]*\))?: (?:\S+: not a program|Unknown identifier)")
ERROR = re.compile(r":(\d+):\d+: error(?:\([^)]*\))?: (.*)")
DEF = re.compile(r"(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:partial\s+)?def\s+([A-Za-z0-9_.?!']+)")


def generated(spec, command):
    """The namespace and command lines mirroring the defs of `spec`."""
    out, ns = [], []
    for line in open(spec):
        if m := re.match(r"namespace\s+(\S+)", line):
            ns.append(m.group(1))
            out.append(f"namespace {m.group(1)}")
        elif (m := re.match(r"end\s+(\S+)", line)) and ns and ns[-1] == m.group(1):
            ns.pop()
            out.append(f"end {m.group(1)}")
        elif m := DEF.match(line):
            out.append(f"{command} {m.group(1)}")
    return out


def compile_errors(path):
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ.get("PATH", ""))
    r = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True, env=env)
    return r.stdout + r.stderr


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("spec")
    p.add_argument("out")
    p.add_argument("--header", required=True)
    p.add_argument("--command", default="derive_inv")
    a = p.parse_args()
    lines = open(a.header).read().rstrip("\n").split("\n") + [""] + generated(a.spec, a.command)
    while True:
        open(a.out, "w").write("\n".join(lines) + "\n")
        txt = compile_errors(a.out)
        drop = {int(m.group(1)) for m in NOT_A_PROGRAM.finditer(txt)}
        drop = {n for n in drop if lines[n - 1].startswith(a.command + " ")}
        if not drop:
            break
        lines = [l for i, l in enumerate(lines, 1) if i not in drop]
    failing = {}
    for n, msg in ERROR.findall(txt):
        failing.setdefault(int(n), msg)
    for n, msg in sorted(failing.items()):
        print(f"{a.out}:{n}: {lines[n - 1][:60]}  --  {msg[:110]}")
    kept = sum(1 for l in lines if l.startswith(a.command + " "))
    print(f"{kept} {a.command} lines, {len(failing)} failing")
    sys.exit(1 if failing else 0)


if __name__ == "__main__":
    main()
