# svm-lean

An executable Lean 4 model of the Solana runtime (SVM), written to capture
its consensus-relevant semantics so that

- properties of on-chain programs can be proved against it,
- two sBPF binaries can be proved equivalent (optimized vs. reference),
- tooling (effect analysis, compute-unit bounds, symbolic execution) can be
  built on the same definitions.

Firedancer is the primary source the model is written against; Agave is the
second differential oracle.  Scope, boundaries, architecture and milestones
are in [docs/PLAN.md](docs/PLAN.md).

## Status

Conformance against Firedancer (test vectors pinned in `PINS`; all numbers
are fixtures or cases with 0 mismatches):

| Area | Oracle | Result |
|---|---|---|
| sBPF v0-v3 decode, verifier, interpreter, compute units | Firedancer `instr_test` vectors | 2827 / 2827 |
| same, multi-instruction programs, calls, CU exhaustion | differential vs. Firedancer's VM (`scripts/vmdiff.sh`) | 330 000 random programs |
| Input serialization (all ABIs and feature modes) | `vm_serialization` fixtures | 1000 / 1000 |
| ELF loader (lenient v0-v2 and strict v3), incl. error codes | `elf_loader` fixtures | 1955 / 1955 |
| Syscalls: logging, memory ops, hashes, PDA, sysvars, return data, stack height, alloc | `syscall` fixtures | 997 match, 6579 skipped (unmodelled) |
| Program execution: load, verify, serialize, run, deserialize, account rules | `instr/vm-programs` | 2359 match, 1042 skipped (unmodelled) |
| System program (incl. durable nonces) | `instr/system` | 7400 / 7400 |
| Compute budget program, loader dispatch | `instr/{compute-budget,bpf-loader*,unknown}` | 2690 / 2690 |

Skipped fixtures reach a part of the runtime the model does not define
yet; the executor reports this explicitly (`InstrOutcome.unmodelled`) and
never approximates.  Not modelled yet: CPI, `sol_get_processed_sibling_instruction`,
upgradeable-loader management instructions, cryptographic syscalls (curve25519,
bn254, secp256k1, poseidon, big_mod_exp), precompiles, the vote and zk programs,
transactions and blocks.

Proofs: interpreter metering and fuel adequacy, a metering-free execution
relation with soundness and completeness theorems, program refinement and
equivalence with a simulation principle, symbolic-execution tactics, and a
first optimized-vs-reference refinement (`Svm/Examples/Halve.lean`).

## Layout

    Svm/Spec          pure semantics; what theorems are about
    Svm/Proof         lemmas and (later) the program logic
    Svm/Conformance   the observable-equivalence contract
    Svm/Harness       test drivers (IO)
    Main.lean         svm-test executable

`Svm/Spec` is directly executable, so there is no separate `Exec` layer yet;
one is added only where a spec data structure proves too slow, together with
a refinement theorem.

## Building and testing

    scripts/test.sh <path to a firedancer checkout>

builds everything, checks the import layering and the no-`sorry` rule, and
runs the instruction vectors.  The fixture suites need a checkout of
`firedancer-io/test-vectors` at the commit in Firedancer's
`contrib/test/test-vectors-commit-sha.txt`:

    svm-test syscall   <test-vectors>/syscall/fixtures
    svm-test serialize <test-vectors>/vm_serialization/fixtures
    svm-test elf       <test-vectors>/elf_loader/fixtures
    svm-test instrfx   <test-vectors>/instr/fixtures/<dir>
    scripts/vmdiff.sh  <firedancer checkout> [count] [seed]  The toolchain is pinned in `lean-toolchain`; the
Firedancer commit the model corresponds to is in `PINS`.

## Conventions

- Every spec definition names the Firedancer function it models (file and
  function, no line numbers) and the Agave counterpart.
- Version- and feature-gated behaviour is a function of explicit data
  (`SbpfVersion`, `FeatureSet`).  The model defines current mainnet
  behaviour: for gates already active on mainnet (listed in
  `Svm/Spec/Mainnet.lean`, snapshot in `data/`) the pre-activation branch is
  left out, and fixtures that disable such a gate are skipped as `baseline`.
  Pending gates keep both branches.
- Machine words are `BitVec`; sizes, program counters and compute units are
  `Nat`.
- No `sorry`; axioms only in the crypto interface.
- A new semantic lands together with its oracle test.
