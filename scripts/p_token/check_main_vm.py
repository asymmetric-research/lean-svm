#!/usr/bin/env python3
"""Check Carlo's six proofs and the current executor in one Lean environment."""

import argparse
import fcntl
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/p-token"
COMMIT = "2f89efb2954c59f536e42fec6779cb08518cdf85"
UPSTREAM = "https://github.com/two-heart/lean-svm.git"
HANDLERS = ("Transfer", "TransferChecked", "MintTo", "MintToChecked", "Burn", "BurnChecked")
OLD_MODULES = [f"Svm.Examples.PTokenAny.{name}" for name in HANDLERS] + ["Svm.Proof.ExecutorStart"]
SHARED_MODULES = (
    "WordBalance", "Funding", "Conservation", "OutputSize", "InstructionEffect",
    "FieldRules", "FieldFrame", "Endpoints", "NativeFlag",
)
REFINEMENT_MODULES = (
    "Memory", "Instruction", "Machine", "Execution", "Syscalls", "Trace",
    "Offsets", "AccountFields", "Serialization", "BankFields", "AccountFrame",
    "Image", "Funds", "BankEffects", "Inventory", "LiveAccounts",
)
IMPORT = re.compile(r"^import (Svm(?:\.\w+)+)$", re.MULTILINE)
# Preserve string literals, including the ELF hex strings. Namespace and simp
# attribute names must differ so both versions can be imported by one theorem.
NAMES = re.compile(r'"(?:\\[\s\S]|[^"\\])*"|\b(Svm|sbpf|Carlo)\b')


def rename(source):
    names = {"Svm": "ProofVM", "sbpf": "carlo_sbpf", "Carlo": "ProofFunds"}
    return NAMES.sub(lambda match: names.get(match[1], match[0]), source)


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", nargs="?", type=Path, help="Git repository containing Carlo's pinned commit")
    parser.add_argument("--cache", type=Path,
                        default=Path(os.environ.get("P_TOKEN_PROOF_CACHE", ROOT / ".lake" / "p-token-proof-vm")))
    args = parser.parse_args()
    cache = args.cache.resolve()
    if cache == ROOT or (cache / ".git").exists():
        parser.error("the cache must be a separate build directory")
    cache.mkdir(parents=True, exist_ok=True)

    with (cache / "check.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        check(args.checkout, cache)


def check(checkout, cache):
    def present(repo):
        return subprocess.run(["git", "-C", repo, "cat-file", "-e", f"{COMMIT}^{{commit}}"],
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0

    if checkout is None:
        checkout = ROOT
        if not present(checkout):
            checkout = cache / "upstream.git"
            if not present(checkout):
                subprocess.run(["git", "init", "--quiet", "--bare", checkout], check=True)
                subprocess.run(["git", "-C", checkout, "fetch", "--no-tags", "--depth=1", UPSTREAM, COMMIT], check=True)

    def upstream(path):
        return subprocess.check_output(["git", "-C", checkout, "show", f"{COMMIT}:{path}"])

    toolchain = upstream("lean-toolchain")
    if toolchain != (ROOT / "lean-toolchain").read_bytes():
        raise SystemExit("Lean toolchains differ")
    if upstream("programs/external/p_token.so") != (EXAMPLE / "spl_p_token-1.0.0.so").read_bytes():
        raise SystemExit("p-token ELF bytes differ")
    write(cache / "lean-toolchain", toolchain)
    write(cache / "lakefile.toml", b'name = "proofvm"\nversion = "0.1.0"\n[[lean_lib]]\nname = "ProofVM"\n[[lean_lib]]\nname = "ProofFunds"\n')
    pending = list(OLD_MODULES)
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        source = upstream(module.replace(".", "/") + ".lean").decode()
        pending.extend(IMPORT.findall(source))
        path = module.replace("Svm.", "ProofVM.", 1).replace(".", "/") + ".lean"
        write(cache / path, rename(source).encode())
    for name in SHARED_MODULES:
        path = ROOT / "Svm/Proof/WordBalance.lean" if name == "WordBalance" else EXAMPLE / "Carlo" / f"{name}.lean"
        write(cache / "ProofFunds" / f"{name}.lean", rename(path.read_text()).encode())

    # Serialize the large generated handler builds to bound peak memory.
    targets = [name.replace("Svm.", "ProofVM.", 1) for name in OLD_MODULES]
    for target in targets + ["ProofFunds.FieldFrame", "ProofFunds.Endpoints", "ProofFunds.NativeFlag"]:
        subprocess.run(["lake", "--log-level=error", "build", target], cwd=cache, check=True)
    subprocess.run(["lake", "build", "Svm.Proof.BankRecord", "Svm.Proof.SyscallAccounts", "Svm.Proof.AlignedInput",
                    "Svm.Examples.PToken.LedgerTransfer"],
                   cwd=ROOT, check=True)
    lib = cache / ".lake/build/lib/lean"
    out = lib / "Refinement"
    out.mkdir(exist_ok=True)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [ROOT / ".lake/build/lib/lean", lib]))}
    for name in REFINEMENT_MODULES:
        subprocess.run(["lean", "-DwarningAsError=true", "-R", EXAMPLE, "-o", out / f"{name}.olean",
                        EXAMPLE / "Refinement" / f"{name}.lean"], cwd=ROOT, env=env, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", EXAMPLE / "Refinement/Check.lean",
                    EXAMPLE / "spl_p_token-1.0.0.so"], cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
