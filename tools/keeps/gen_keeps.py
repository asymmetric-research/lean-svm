#!/usr/bin/env python3
"""gen_keeps.py SPEC.lean : print namespace-mirrored `derive_inv` lines for each def."""
import re, sys
ns=[]; out=[]
for line in open(sys.argv[1]):
    m=re.match(r'namespace\s+(\S+)',line)
    if m: ns.append(m.group(1)); out.append(f"namespace {m.group(1)}"); continue
    m=re.match(r'end\s+(\S+)',line)
    if m and ns and ns[-1]==m.group(1): ns.pop(); out.append(f"end {m.group(1)}"); continue
    m=re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:partial\s+)?def\s+([A-Za-z0-9_.?!\']+)',line)
    if m: out.append(f"derive_inv {m.group(1)}")
print("\n".join(out))
