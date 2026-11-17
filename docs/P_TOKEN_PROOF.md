# P-token funds verification

**Status: incomplete. This work does not prove that p-token cannot lose funds.**

The isolated branch is `proof/p-token-funds`. Its SVM base is recorded in
`examples/p-token/manifest.json`; it incorporates main's integer-read,
instruction-decoding, and program-loader-cache speedups through `04e8842`.
The original checkout is not modified by this work.

## Target and meaning

The target is the unmodified `spl_p_token-1.0.0.so` bundled in Agave at
`e2e0c9e72d848aa53cb4b4139ba81efb662fb92f`, SHA-256
`8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697`.
The artifact is included for reproducibility. Its provenance is
https://github.com/anza-xyz/agave/blob/e2e0c9e72d848aa53cb4b4139ba81efb662fb92f/program-binaries/src/programs/spl_p_token-1.0.0.so.
The deployed mainnet program's identity has NOT been checked.

The locally available token source at `57bd873fdec3f6c7585068b190f6122e998cd4df`
was inspected to formulate obligations. It has NOT been shown to build this
binary. No source-to-binary correspondence is assumed by the local block proof.

"No loss" needs multiple properties, rather than equality of balances after
every call:

* Transfers debit and credit exactly the same amount of the same mint.
* Authorized burns reduce account balances and mint supply equally.
* Authorized minting increases balances and supply equally.
* A debit requires the appropriate owner/delegate/multisig authorization,
  including the program's documented system-owner/incinerator exceptions.
* Non-native accounts cannot close with a positive token balance. Native
  closure returns the lamports; native transfers preserve rent backing.
* Failed transactions commit no program writes, with explicit exceptions for
  transaction fees and durable nonce advancement.
* Initialization and all other instructions preserve the invariants needed by
  these properties, over arbitrary transaction sequences.

These are safety claims. They do not promise availability despite freezes,
authority revocation, intentional burns, or program upgrades.

## Checked results

`Svm/Examples/PToken/Accounting.lean` proves universal arithmetic lemmas for
64-bit transfers, burns, minting, native backing, and closing. Totals are in
`Nat`, not modular arithmetic. The supply invariant explicitly includes the
balances of all other accounts of the mint. It is a hypothesis, not a
reachable-state theorem. A checked negative example shows the wraparound
possible if that hypothesis is dropped; it is not a reachable exploit.

`Svm/Examples/PToken/TransferBlock.lean` proves the effects of the actual five
instructions at `.text` PCs 5183–5187. For arbitrary amounts and balances,
the block subtracts the requested amount, stores the source balance, loads
the destination balance, adds the same amount, and stores the destination.
Under the supply invariant, the two written amounts conserve the mathematical
total. The proof specifies the resulting memory as two `Memory.store`
operations and the next PC as 5188.

This is a local block theorem, with explicit assumptions about entry registers,
successful address translations, destination loading after the source store,
and disabled virtual-address adjustment. It does not prove account-memory
separation or final readback, and does not establish that all successful
transfers take this path. `hasTransferBlock_of_words` connects the instruction
decoding to concrete words. `check_artifact.py` checks those words against the
pinned ELF and checks that no relocation touches them; that artifact check is
an executable check, not a Lean theorem about ELF loading.

`Svm/Proof/Steps.lean` provides a composable finite execution-prefix relation
and proves its adequacy for the metered interpreter. It accounts for the five
CUs of the local block, not the cost of an entire transfer.

`Svm/Examples/PToken/Runtime.lean` proves that the runtime's successful pop
balance check implies lamport conservation, and that a failed transaction's
commit preserves every account other than the fee payer and durable nonce.
The first theorem assumes the relevant frame is present. Neither theorem
establishes token balance conservation inside account data.

The axiom audit for the new theorems reports only `propext`, `Classical.choice`,
and `Quot.sound` (or subsets). No new axioms, admissions, `native_decide`, or
compiler-trust axioms are used in these proofs.

## Binary regressions

`Svm/Harness/PToken.lean` runs 110 concrete scenarios in three account-mapping
modes: copied input, direct mapping, and virtual-address-adjusted direct
account pointers. It uses the runtime loader, verifier, entrypoint, account
serialization/deserialization, and top-level execution. The profiles include
the SVM's assumed feature baseline, v0 reenablement, instruction-data offset,
and the general sysvar syscall. They are explicit test profiles, not a claim
to reproduce the full current mainnet feature set. Rent is supplied with
3480 lamports/byte-year and a 2.0 exemption threshold.

The tests include transfer/checked transfer, burn/checked burn, mint/checked
mint, missing signatures, wrong authorities, delegate allowance exhaustion,
self-aliasing, frozen and mismatched-mint accounts, readonly and externally
owned accounts, truncated data, CU exhaustion, native transfer/synchronization,
and account closure. Every successful case checks complete account bytes,
lamports, owner, executable status, unchanged accounts, and total instruction
lamports. Rejection tests check exact errors; they do not mistake failed
instruction scratch state for committed transaction state.

These are finite tests. Multisig, batch instructions, all initialization and
authority-management paths, arbitrary byte inputs, and all instruction
sequences are not exhaustively covered. No reference-validator differential
run was performed for these new p-token cases.

As a non-vacuity check on the test harness, replacing the destination ADD
instruction with SUB in a temporary copy of the ELF causes 24 cases to fail,
including concrete balance mismatches in each account-mapping mode.
`scripts/p_token/check_mutation.py` reproduces this check.

Run all completed checks:

```sh
scripts/check_p_token.sh
```

The command prints the incomplete status even when the component checks pass.
Use `scripts/check_p_token.sh --require-complete` for a gate that exits 2 until
the whole-program claim is established.

Reproduce a concrete execution trace:

```sh
.lake/build/bin/p-token-check --trace transfer/false/10/20/4
.lake/build/bin/p-token-check --trace native/sync-donation
```

The tracing helper is diagnostic; proofs use the original interpreter.

## Outstanding proof work

The machine-readable list is in `examples/p-token/manifest.json`. The next
substantial step is a memory/serialization proof library that turns the local
block's hypotheses and two stores into account-level pre/postconditions.
Then prove entrypoint paths, owner/delegate/multisig checks, and every
instruction's preservation of the global supply and native-backing invariants.
Initialization must establish those invariants, and transaction composition
must extend them to arbitrary reachable histories. The SVM's conformance tests
do not themselves prove equivalence to a production validator.

There is no whole-program certificate and no implemented Rust property-macro
frontend in this branch. The result is a checked foundation and binary test
harness for that workflow, not the requested complete no-loss proof.
