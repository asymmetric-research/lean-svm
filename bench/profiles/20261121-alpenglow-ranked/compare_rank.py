"""Build a diagnostic svm-test that times both rank functions on each actual input.

Pinned Lean toolchain, Linux x86_64. Use an uninstrumented binary for replay
timings. This compiles a copy of the generated C; Lake artifacts are untouched.
"""
import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


def command(artifact):
    log = json.loads(Path(str(artifact) + ".trace").read_text())["log"]
    line, = [row["message"][3:] for row in log if row["message"].startswith(".> ")]
    return shlex.split(line)


WRAPPER = r"""
extern int dprintf(int, const char *, ...);
struct rank_time { long sec, nsec; };
extern int clock_gettime(int, struct rank_time *);
extern lean_object *lp_svm_Svm_Alpenglow_ranked(lean_object *);
static unsigned long long calls, rows, spec_ns, exec_ns;
static unsigned long long now_ns(void) {
    struct rank_time t;
    if (clock_gettime(1 /* CLOCK_MONOTONIC */, &t)) __builtin_trap();
    return 1000000000ULL*t.sec + t.nsec;
}
static lean_object *counted(lean_object *);
LEAN_EXPORT lean_object *lp_svm_Svm_Exec_Alpenglow_ranked(lean_object *v) {
    lean_object *s, *e;
    rows += lean_array_size(v); lean_inc(v);
    unsigned long long start = now_ns(), mid;
    if (calls++ % 2 == 0) {
        s = lp_svm_Svm_Alpenglow_ranked(v); mid = now_ns();
        e = counted(v); exec_ns += now_ns()-mid; spec_ns += mid-start;
    } else {
        e = counted(v); mid = now_ns();
        s = lp_svm_Svm_Alpenglow_ranked(v); spec_ns += now_ns()-mid; exec_ns += mid-start;
    }
    if (lean_array_size(s) != lean_array_size(e)) __builtin_trap();
    /* Both sorts retain input rows. Compare every position, not just signers. */
    for (size_t i=0; i<lean_array_size(s); ++i)
        if (lean_array_get_core(s,i) != lean_array_get_core(e,i)) __builtin_trap();
    lean_dec(s);
    return e;
}
__attribute__((destructor)) static void report_rank(void) {
    dprintf(2,"ranked calls=%llu input_rows=%llu spec_ns=%llu exec_ns=%llu\n",
            calls,rows,spec_ns,exec_ns);
}
static lean_object *counted(lean_object *ARG){
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    root = args.checkout.resolve()
    ir = root / ".lake/build/ir/Svm/Exec/Alpenglow.c"
    binary = root / ".lake/build/bin/svm-test"
    obj = Path(str(ir) + ".o.export")
    rsp = Path(str(binary) + ".rsp")
    pattern = r"^LEAN_EXPORT lean_object\* lp_svm_Svm_Exec_Alpenglow_ranked\(lean_object\* (\w+)\)\{"
    src, n = re.subn(pattern, lambda m: WRAPPER.replace("ARG", m[1]), ir.read_text(), flags=re.M)
    if n != 1:
        raise ValueError("expected exactly one generated ranked definition")
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d/"rank.c").write_text(src)
        cc = command(obj)
        cc[cc.index(str(ir))] = str(d/"rank.c")
        cc[cc.index(str(obj))] = str(d/"rank.o")
        subprocess.run(cc, cwd=root, check=True)
        text = rsp.read_text()
        assert text.count(f'"{obj}"') == 1
        (d/"link.rsp").write_text(text.replace(f'"{obj}"', f'"{d}/rank.o"'))
        cc = command(binary)
        cc[cc.index("@" + str(rsp))] = "@" + str(d/"link.rsp")
        cc[cc.index(str(binary))] = str(args.output.resolve())
        subprocess.run(cc, cwd=root, check=True)
