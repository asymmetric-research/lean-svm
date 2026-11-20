# lean-svm

An executable Lean 4 model of the Solana runtime (SVM), written to capture its consensus-relevant semantics such that:

- properties of on-chain programs can be proven against it,
- two sBPF binaries can be proven equivalent (e.g., optimized vs. reference, before vs. after an upgrade),
- tooling (effect analysis, compute-unit bounds, symbolic execution) can be built on the same definitions.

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

## License

This project is licensed under the GNU Affero General Public License v3.0 (AGPL-3.0-only). See [LICENSE](LICENSE) for the full text.

## Layout

    Svm/Spec          pure semantics; what theorems are about
    Svm/Exec          proved executable refinements used by replay
    Svm/Proof         lemmas and (later) the program logic
    Svm/Conformance   the observable-equivalence contract
    Svm/Harness       test drivers (IO)
    Main.lean         svm-test executable

`import Svm.Spec` is sufficient for execution and proofs. `import Svm.Exec`
adds proved compiler replacements for the VM, memory operations, loading
and block replay. `Svm.Exec.executeBlock_eq` covers replay with *any*
`Exec.ProgramCache`, including an empty cache or one built under different
features. A bank does not supply a loader.

Mainnet replay authenticates the captured transaction packets before
executing a block. `Svm.Wire.verify` checks legacy, v0 and v1 packets;
`VerifiedTxn.signer_verified` relates each signer privilege to a verified
signature over the original message bytes. See [replay inputs and older
dumps](docs/STATUS.md#mainnet-replay).

## P-token funds proof

The current VM and bank verify the pinned p-token ELF’s Transfer, MintTo and
Burn instructions and their checked variants. For one successful call, Lean
proves authorization over the serialized records, exact changes at the
participating bank keys under an accounted opening supply, and preservation
of bystanders. The proof handles aliased arguments, including self-transfers.
Covered batches of ordinary owner transfers also preserve supply across
within-slot transaction histories. Every failed modeled transaction preserves
the token-program-owned bank accounts.

Run `scripts/check_p_token.sh` to check the theorems and ELF regressions.
The whole-program result still requires the remaining instructions, wrapped
SOL lifecycle, other memory modes and successful mixed transactions.
[Guarantees, assumptions and open cases](docs/P_TOKEN_PROOF.md)

`import Svm.Proof` exposes the execution, memory, aliasing, and account
writeback lemmas used by the example. [Memory proof helpers](docs/P_TOKEN_PROOF.md#using-the-memory-proof-helpers)

## Goals

- Implement the Solana runtime in Lean, including execution of multiple transactions (block execution).
The implementation should pass the test vectors (`firedancer-io/test-vectors`) for the implemented components.
Passing these tests is a conformance goal; proving equivalence to Firedancer or Agave is a separate goal.

- Backtest on Mainnet-Beta by running the Lean SVM implementation on every block since the latest supported feature activation. For simplicity, we replay one block at a time without storing and aggregating accounts across multiple blocks (as this much memory is hard to manage in Lean).

- Prove on-chain program assertions: having a Lean SVM implementation means we can prove useful theorems about real-world on-chain programs. The idea is to introduce a new assertion, `lean_assert!`, in the Rust compilation toolchain (or reuse `debug_assert!`) to generate assertions that can be proven formally correct using this model. This could also be used for program upgrades: proving invariants and showing that some properties still hold after updates.

- Prove optimizations for reducing CUs: programs are compiled from Rust and are not really optimized for CUs. This Lean infrastructure could be used to introduce new optimizations that can run on the compiled code to obtain cheaper and more efficient programs, while supplying a formal proof that the two program versions are equivalent.

    - (Optional) Constrained memoization, including trace constraint memorization using our model on the most frequently used programs to speed up replay.

- Prove useful properties of the runtime itself, such as "no transaction can execute twice", "no program can create SOL", or some properties about the accounts model and CPI.

- Prove partial equivalence between Firedancer and Agave by establishing equivalent behavior for small pieces of the runtime, such as syscalls, to support more complex proofs.

- Formalize SIMDs. Imagine this scenario: a new runtime SIMD is about to be introduced, and the author provides the usual Markdown description. The author could provide a Lean PR to this repository, specifying the spec and code changes in detail, in such a way that the resulting implementation is not tied to how Agave (or Firedancer) implements it first.

- (Optional) Generate a runtime in a native language from the lean model that can replay mainnet blocks in under 200ms

- (Optional) Prove equivalence between the Lean SVM and the native runtime generated from it.

- Prove full equivalence of the SVM between Firedancer and Agave. This is the most ambitious long-term goal: a complete equivalence proof between the two runtimes.

- (Optional) Develop a smart contract framework in Lean. Smart contracts can then be developed in Lean (vs pure Rust, C, Rust+anchor, etc.) and compiled to sBPF. A complier could do very high level optimizations and generate proofs of correctness for the compiled code above and beyond what llvm can do.
