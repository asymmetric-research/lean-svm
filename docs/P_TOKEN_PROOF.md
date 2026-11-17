# P-token funds verification

**Status: incomplete. This work does not prove that p-token cannot lose funds.**

The isolated branch is `proof/p-token-funds`. Commit `9403dd7` captures
the performance changes from the local `main` working tree on top of
`04e8842`, including native `UInt64` machine words and in-place VM stores.
`examples/p-token/manifest.json` records both revisions.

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

The local theorem `transfer_block_of_translations` assumes the entry registers,
successful address translations, and the destination load after the source store.
It works with either setting of virtual-address adjustment because a store that
already translates requires no growth. `hasTransferBlock_of_words` connects the instruction
decoding to concrete words. `check_artifact.py` checks those words against the
pinned ELF and checks that no relocation touches them; that artifact check is
an executable check, not a Lean theorem about ELF loading.

`FlatTransfer.readback` in `Svm/Examples/PToken/TransferReadback.lean`
discharges the address translation and load assumptions for one contiguous
input region. In the three-account, aligned transfer layout, each token
amount starts 64 bytes into its account data. The source data starts at
input offset `0x60` and the destination data starts at `0x2968`. The
compiled stores therefore target offsets `0xa0` and `0x29a8`.
The theorem starts at PC 5183 with an arbitrary sufficiently long input
buffer, the input base in r1, the source balance in r3, a sufficient source
balance for the amount in r2, and the supply invariant. It proves that
reading the final buffer gives the exact debit and credit in natural numbers.
The buffer retains its length and every byte outside the two fields agrees
with the original.

`FlatTransfer.readback_serialized` carries those results through the runtime's
`Serialized.bufferAfter`. Given the flat descriptor, entry state, and room for
both 165-byte token accounts, reading offset 64 of each copied-back account-data
slice yields the exact debit and credit. The proof applies to arbitrary bytes
and amounts satisfying the entry hypotheses.

An account-level theorem still needs to establish that serialization puts the
specified account keys at these offsets, carry the block result to successful
program exit, and show that the deserializer writes each slice to its resolved
transaction account. Duplicate instruction positions can refer to one underlying
account and require a separate self-transfer case.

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

## Using the memory proof helpers

`import Svm.Proof` makes the helpers available to any program proof. For
example, the only memory premise for reading a stored eight-byte balance
from a resolved input region is that the field fits in that region.

```lean
import Svm.Proof

open Svm

example {m : Memory} {i : Nat} {r : InputRegion} (slot : m.input[i]? = some r)
    (off : Nat) (v : U64) (room : off + 8 ≤ r.data.size) :
    (m.store ⟨.input i, off⟩ 8 v).load ⟨.input i, off⟩ 8 = v := by
  rw [Memory.load_store_input slot off 8 v room, Nat.mod_eq_of_lt v.toNat_lt, UInt64.ofNat_toNat]
```

| Proof obligation | Helper |
| --- | --- |
| Read back the low bytes of a narrower field | `Memory.load_store_input` |
| Select a segment by its reserved bounds, then translate a field within its current data length | `Memory.inputIdx_eq_of_bounds`, `Memory.translate_input` |
| Keep a second read intact across a store in another region or a disjoint byte interval | `Memory.load_store_disjoint` |
| Show an already-translatable store needs no account growth | `Memory.growForWrite_eq_of_translate` |
| Translate an input-relative address and retain the flat layout across a store | `FlatInput.translate`, `FlatInput.store` |
| Recover the whole copied buffer and read a field relative to an account slice | `FlatInput.bufferAfter`, `readU64LE_extract` |
| Identify the transaction account updated by a successful data write and preserve every other slot | `TxnCtx.setDataFromSlice_accounts` |

The optimized interpreter uses `storeLE64`. The theorem `storeLE64_eq_storeLE`
lets program proofs reason about its output using the byte-level `storeLE`
specification at any write width.

## Binary regressions

`Svm/Harness/PToken.lean` runs 110 concrete scenarios with flat copied input,
segmented copied account data, and segmented directly mapped account data.
The last profile also enables direct account pointers. The middle profile
enables virtual-address adjustment to exercise separate account-data regions.
The harness uses the runtime loader, verifier, entrypoint, account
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
step for ordinary transfers is to derive the flat descriptor and account
offsets from successful serialization, then identify the transaction keys that
receive the copied-back data.
Then prove entrypoint paths, owner/delegate/multisig checks, and every
instruction's preservation of the global supply and native-backing invariants.
Initialization must establish those invariants, and transaction composition
must extend them to arbitrary reachable histories. The SVM's conformance tests
do not themselves prove equivalence to a production validator.

There is no whole-program certificate and no implemented Rust property-macro
frontend in this branch. The result is a checked foundation and binary test
harness for that workflow, not the requested complete no-loss proof.
