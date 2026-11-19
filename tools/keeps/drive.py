#!/usr/bin/env python3
"""drive.py OUT.lean : compile, drop `derive_inv` lines for defs that are not stateful programs,
repeat; then print the remaining errors grouped by line."""
import re, subprocess, sys, os
out=sys.argv[1]
env=dict(os.environ, PATH=os.path.expanduser("~/.elan/bin")+":"+os.environ["PATH"])
while True:
    r=subprocess.run(["lake","env","lean",out],capture_output=True,text=True,env=env,cwd=os.path.expanduser("~/Documents/svm-lean"))
    txt=r.stdout+r.stderr
    drop=set(int(m.group(1)) for m in re.finditer(r':(\d+):\d+: error(?:\(lean\.unknownIdentifier\): Unknown identifier|: inv_stmt: not a stateful program)',txt))
    if not drop: break
    L=open(out).read().split("\n")
    L=[l for i,l in enumerate(L,1) if i not in drop]
    open(out,"w").write("\n".join(L))
errs=re.findall(r':(\d+):\d+: error(?:\([^)]*\))?: (.*)',txt)
L=open(out).read().split("\n")
seen=set()
for ln,msg in errs:
    ln=int(ln)
    if ln in seen: continue
    seen.add(ln); print(f"{ln}: {L[ln-1][:60]} :: {msg[:110]}")
print(f"{len(seen)} failing lines; {sum(1 for l in L if l.startswith('derive_inv'))} derive lines")
