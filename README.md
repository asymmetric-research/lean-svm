# lean-svm

An executable Lean 4 model of the Solana runtime (SVM), written to capture its consensus-relevant semantics such that:

- properties of on-chain programs can be proven against it,
- two sBPF binaries can be proven equivalent (e.g., optimized vs. reference, before vs. after an upgrade),
- tooling (effect analysis, compute-unit bounds, symbolic execution) can be built on the same definitions.

## Building and testing

    lake test

This builds the `SvmTest` library and runs the tests in `Svm/Test`, which need nothing outside the repository. Building the library also checks the axioms of the headline theorems and of every executable refinement. `lake test -- <name>...` runs only the named tests; `TestMain.lean` lists them.

    scripts/test.sh <path to a Firedancer checkout>

This command builds everything, checks import layering and the no-`sorry` rule, runs `lake test`, and runs the conformance tests. The wire suite uses a C compiler and Cargo: `scripts/test_wire_oracles.sh <firedancer checkout>` compares Lean's parser and signature verdicts, exact signed slices and ordered signer keys with the Firedancer revision in `PINS` and the Agave crates in `scripts/wire_oracle/Cargo.lock`. The `svm-test` executable is built at `.lake/build/bin/svm-test` and supports these subcommands:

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

The native ZK ElGamal proof program supports context close and all twelve verification instructions, with inline or account-backed proof data. To compare errors, compute units and account writes against the pinned ZK fixtures:

    .lake/build/bin/svm-test instrfx <test-vectors>/instr/fixtures/zk_sdk

Epoch transitions run before the slot's transactions. The bank rotates its stake snapshots, activates features, and calculates vote and stake rewards. The following blocks pay stake accounts by **block height**, including when slots were skipped. The block suite checks bank hashes, capitalization, leader schedules and stake delegation fields. `lake test` also runs two four-block chains against a pinned Firedancer oracle: one crosses an epoch boundary with a pending feature, and one restarts during a two-partition payout.

The mainnet and bench subcommands replay blocks dumped by Firedancer: `block-<slot>.blockctx`, `block-<slot>.footer` and the signed packets in `block-<slot>.wire` (see [bench/README.md](bench/README.md)):

    svm-test mainnet [--execution-only] [--dup] <dump-dir | blockctx>
    svm-test mainnet-chain <dump-dir>
    svm-test mainnet-trace <blockctx> <footer> <txn-fixture-dir>
    svm-test bench         <blockctx> <footer>

`mainnet` authenticates and replays each block in the directory, or the one block given, on its own and compares the bank hash, capitalization and lattice hash with the dump. `--execution-only` is for older dumps without `.wire` files: it executes the dumped transactions without checking signatures. `--dup` also resubmits each transaction after it commits, on blocks that replay correctly, and fails if a copy executes. `mainnet-chain` replays consecutive blocks, each on the model's state after the previous one. `mainnet-trace` shows where the model and the block part ways, using the transaction fixtures Firedancer dumped for the same slot. `bench` times one block and prints JSON; `tools/bench/bench.py` runs it.

For mainnet replay across epochs, apply `tools/fd_oracle/epoch_dump.patch` after `replay_dump.patch` at the Firedancer pin and set `FD_DUMP_EPOCH_STATE=1` when capturing the initial bank. This opts into capturing all delegations, feature accounts, historical validator sets and genesis timing. Older sparse dumps can replay ordinary slots but cannot supply the missing epoch state.

[`BlockCapture`](Svm/Harness/BlockCapture.lean) decodes what the context reports.
An ordinary fixture supplies the whole test world: its bank synthesizes missing
enabled feature accounts, except where a row explicitly reports zero lamports.
A sparse replay seed never synthesizes those accounts or assumes it knows all
stake keys. In a chain, the carried parent wins, including known deletions;
the next dump fills only addresses the model has not seen. The fixture's
current-transaction view of address lookup tables is a separate execution rule.

To generate cases and compare the sBPF core against Firedancer's VM:

    scripts/vmdiff.sh <Firedancer checkout> [count] [seed]

The toolchain is pinned in `lean-toolchain`.
The Firedancer commit the model corresponds to is in `PINS`.

### Execution results

`executeTxn` returns `Except Gap TxnOutcome`. A modelled instruction failure still produces an outcome: the bank can roll back its writes and charge its fee. A `Gap` means the model lacks semantics or inputs; there is no outcome to commit.

`executeBlock` and `executeBlocks` return `BlockResult`: success, a `BlockError`, or the first `Gap`. Only success carries a successor bank and hash. Checked wire execution also distinguishes packet admission errors by index. Spec replay, cached execution and the benchmark use `SlotBank.prepareBlock` for the same slot-coverage checks.

## License

This project is licensed under the GNU Affero General Public License v3.0 (AGPL-3.0-only). See [LICENSE](LICENSE) for the full text.

## Layout

    Svm/Spec          pure semantics; what theorems are about
    Svm/Exec          proved executable refinements used by replay
    Svm/Proof         lemmas and (later) the program logic
    Svm/Conformance   the observable-equivalence contract
    Svm/Harness       test drivers (IO)
    Svm/Test          self-contained tests and axiom audits (`lake test`)
    Main.lean         svm-test executable
    TestMain.lean     `lake test` driver

`import Svm.Spec` is sufficient for execution and proofs. `import Svm.Exec`
adds proved compiler replacements for the VM, memory operations, loading
and block replay. `Svm.Exec.executeBlock_eq` covers replay with *any*
`Exec.ProgramCache`, including an empty cache or one built under different
features. A bank does not supply a loader. Replay selects the cache after
block preparation: a change to either the active flags or their activation
slots invalidates cached images, and lookups still check the program's
owner and bytes.
`mainnet-chain` can reuse a prior slot's image on these same conditions.
It retains at most 256 candidate entries and 32 MiB of source data; decoded
images and allocator overhead are additional. `ProgramHistory.select_lookup_eq`
relates lookup to the loader spec, and `MainnetBlock.chainTraceCarrying_eq`
proves that carrying the cache preserves the entire checked replay trace.
Epoch weights and vote snapshots use a finite `PubkeyMap` in the spec.
`Svm.Exec.PubkeyMap.ofArrayWith_eq` proves that building the bucketed index
preserves both key order and lookup at every address. Rollover and resumed
payouts use this replacement; each vote snapshot is indexed once.

`SlotBank.accounts` is the finite store of live accounts. Its enumeration is
duplicate-free and its lookup agrees with `bank.account` at every address.
A slot reads through its write delta over a frozen parent; a zero-lamport
write records an explicit deletion. Chained sparse replay carries a set of
known addresses so a later dump cannot undo that deletion. For a complete
bank, `AccountStore.total_put` gives the change to any natural-valued account
sum, and `Ledger.bankCirculating` counts mint holdings without a holder list.

For ZK ElGamal, `Multiscalar.sum253_eq_linearCombination` gives the radix
schedule's meaning as `Σ [kᵢ]Pᵢ` in a commutative additive monoid for
253-bit scalars. `Exec.ZkMultiscalar.msm_eq` is a separate, unconditional
equality on the actual Edwards coordinates: building the digit buckets
preserves the order of additions and hence the verifier's Ristretto identity
test. It does not require treating raw coordinate tuples as group elements.

`Svm.executeWireBlock` authenticates ordered legacy, v0 or v1 packets
before executing a block. On success, `executeWireBlock_packet` relates
each transaction, signer and status-cache key to its packet at the same
index. Wire errors carry the packet index; execution errors are distinct.
Checked mainnet replay uses the same admission and execution phases with
a dump consistency check in between. See [replay inputs and older
dumps](bench/README.md).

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

- (Optional) Develop a smart contract framework in Lean. Smart contracts can then be developed in Lean (vs pure Rust, C, Rust+anchor, etc.) and compiled to sBPF. A compiler could do very high level optimizations and generate proofs of correctness for the compiled code above and beyond what llvm can do.
