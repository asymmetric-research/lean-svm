"""Link a diagnostic copy of a built svm-test; never modify its Lake artifacts.

For the pinned Lean toolchain. Count actual prepareImage evaluations, and on
the history build count reads of thunks already forced *before* this slot.
Run the resulting binary single-threaded. Use the normal binaries for timing.
"""
import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


COUNTERS = r"""
extern int dprintf(int, const char *, ...);
static unsigned long prepares, slots, used, hits, negative_hits;
static unsigned n;
static struct { const void *ptr; unsigned used, negative; } warm[256];
static void borrowed(lean_object *t) {
    lean_object *v = lean_to_thunk(t)->m_value;
    if (!v) return;
    for (unsigned i=0; i<n; ++i) if (warm[i].ptr == t) return;
    if (n == sizeof(warm)/sizeof(warm[0])) __builtin_trap();
    warm[n].ptr=t; warm[n].used=0; warm[n].negative=lean_is_scalar(v); ++n;
}
static void read_image(lean_object *t) {
    for (unsigned i=0; i<n; ++i) if (warm[i].ptr == t) {
        if (warm[i].negative) ++negative_hits;
        else { ++hits; if (!warm[i].used) ++used; }
        warm[i].used=1; return;
    }
}
__attribute__((destructor)) static void report(void) {
    dprintf(2,"image_counts slots=%lu prepares=%lu distinct_slot_images_reused=%lu "
                   "reused_image_reads=%lu reused_rejection_reads=%lu\n",
            slots,prepares,used,hits,negative_hits);
}
"""


def command(trace):
    lines = json.loads(trace.read_text())["log"]
    line, = [x["message"][3:] for x in lines if x["message"].startswith(".> ")]
    return shlex.split(line)


def instrument(src, fn, pattern, insertion):
    head = re.search(r"^LEAN_EXPORT [^\n]*_" + fn + r"\([^;{}\n]*\)\{\n", src, re.M)
    if not head:
        raise ValueError(f"missing generated definition: {fn}")
    end = re.search(r"\n}\n(?=(?:LEAN_EXPORT|static |lean_object|extern |#))", src[head.end():])
    tail = head.end() + end.start()
    body, count = re.subn(pattern, insertion, src[head.end():tail], flags=re.M)
    if count != 1:
        raise ValueError(f"{fn}: expected one instrumentation site, found {count}")
    return src[:head.end()] + body + src[tail:]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("checkout", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    root = args.checkout.resolve()
    ir = root / ".lake/build/ir/Svm/Exec/ProgramCache.c"
    binary = root / ".lake/build/bin/svm-test"
    src = ir.read_text().replace("#include <lean/lean.h>", "#include <lean/lean.h>\n" + COUNTERS)
    src = instrument(src, "Exec_prepareImage", r"^_start:$", "_start: ++prepares;")
    if "_ProgramHistory_select(" in src:
        src = instrument(src, "ProgramHistory_select", r"^_start:$", "_start: n=0; ++slots;")
        src = instrument(src, "ProgramHistory_borrow", r"^(v_image_\d+_) = lean_ctor_get\([^,]+, 1\);$",
                         r"\g<0> borrowed(\1);")
        src = instrument(src, "Exec_ProgramCache_lookup", r"(v_\w+ = lean_thunk_get_own\((v_\w+)\);)",
                         r"read_image(\2); \1")
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        (d/"cache.c").write_text(src)
        obj = str(ir) + ".o.export"
        cc = command(Path(obj + ".trace"))
        cc[cc.index(str(ir))] = str(d/"cache.c")
        cc[cc.index(obj)] = str(d/"cache.o")
        subprocess.run(cc, cwd=root, check=True)
        rsp = Path(str(binary) + ".rsp")
        text = rsp.read_text()
        assert text.count(f'"{obj}"') == 1
        (d/"link.rsp").write_text(text.replace(f'"{obj}"', f'"{d}/cache.o"'))
        cc = command(Path(str(binary) + ".trace"))
        cc[cc.index("@" + str(rsp))] = "@" + str(d/"link.rsp")
        cc[cc.index(str(binary))] = str(args.output.resolve())
        subprocess.run(cc, cwd=root, check=True)
