# lean-svm

An executable Lean 4 model of the Solana runtime (SVM), written to capture
its consensus-relevant semantics so that

- properties of on-chain programs can be proved against it,
- two sBPF binaries can be proven equivalent (e.g., optimized vs. reference, before vs. after an upgrade),
- tooling (effect analysis, compute-unit bounds, symbolic execution) can be
  built on the same definitions.

## Building and testing

    scripts/test.sh <path to a Firedancer checkout>

This command builds everything, checks the import layering and the no-`sorry` rule, and runs the instruction vectors. The `svm-test` executable is built at `.lake/build/bin/svm-test` and supports these subcommands:

    svm-test instr     <firedancer>/src/flamenco/vm/instr_test
    svm-test vmdiff    <cases> <expected>
    svm-test syscall   <test-vectors>/syscall/fixtures
    svm-test serialize <test-vectors>/vm_serialization/fixtures
    svm-test elf       <test-vectors>/elf_loader/fixtures
    svm-test instrfx   <test-vectors>/instr/fixtures/<dir>
    svm-test txn       <test-vectors>/txn/fixtures
    svm-test block     <test-vectors>/block/fixtures
    svm-test blockdump <src> <dst>

The fixture suites need a checkout of `firedancer-io/test-vectors` at the commit in Firedancer's `contrib/test/test-vectors-commit-sha.txt`. `blockdump` exports post-states from block fixtures in `<src>` to `<dst>` for `gen_chain.py`.

To generate cases and compare the sBPF core against Firedancer's VM:

    scripts/vmdiff.sh <Firedancer checkout> [count] [seed]

The toolchain is pinned in `lean-toolchain`.
The Firedancer commit the model corresponds to is in `PINS`.

## Layout

    Svm/Spec          pure semantics; what theorems are about
    Svm/Proof         lemmas and (later) the program logic
    Svm/Conformance   the observable-equivalence contract
    Svm/Harness       test drivers (IO)
    Main.lean         svm-test executable

`Svm/Spec` is directly executable, so there is no separate `Exec` layer yet;
one is added only where a spec data structure proves too slow, together with
a refinement theorem.

## Milestones

1. Initial implementation of the Solana runtime, intended to execute multiple transactions (block execution).
This version should be a rewrite in Lean that passes the test vectors (`firedancer-io/test-vectors`) for the implemented components.
Note that this milestone version serves as a starting point and does not aim to be proven equivalent to Firedancer or Agave.

2. Backtesting on Mainnet-Beta: in this milestone, we try to run the Lean SVM implementation and backtest it on every block since the latest supported feature activation. For simplicity, we replay one block at a time without storing and aggregating accounts across multiple blocks (as this much memory is hard to manage in Lean).

3. Provable on-chain program assertions: having a Lean SVM implementation means we can prove useful theorems about real-world on-chain programs. The idea is to introduce a new assertion, `lean_assert!`, in the Rust compilation toolchain (or reuse `debug_assert!`) to generate assertions that can be proven formally correct using this model. This could also be used for program upgrades: proving invariants and showing that some properties still hold after updates.

4. Provable optimizations for reducing CUs: programs are compiled from Rust and are not really optimized for CUs. This Lean infrastructure could be used to introduce new optimizations that can run on the compiled code to obtain cheaper and more efficient programs, while supplying a formal proof that the two program versions are equivalent.

    - (Optional) Constraint memorization, including trace constraint memorization using our model on the most frequently used programs to speed up replay.

5. Partial equivalence between Firedancer and Agave. We can start proving equivalence for small pieces of the runtime in both the Agave and Firedancer clients. We start by proving that some syscalls have equivalent behavior to lay the groundwork for more complex proofs later.

6. Formal SIMDs. Imagine this scenario: a new runtime SIMD is about to be introduced, and the author provides the usual Markdown description. The author could provide a Lean PR to this repository, specifying the spec and code changes in detail, in such a way that the resulting implementation is not tied to how Agave (or Firedancer) implements it first.

7. Full equivalence of the SVM between the two clients. This is the hardest milestone and the longest shot, but as a final step, completing the equivalence proof between the runtimes would be the best result this project could achieve.

