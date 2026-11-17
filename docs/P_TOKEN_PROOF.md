# P-token funds verification

**Lean proves account-level conservation for the non-native transfer suffix that
starts at PC 5183. The whole-program no-loss property remains open.**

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

The strongest result is `FlatTransfer.resolved_writeback` in
`Svm/Examples/PToken/TransferWriteback.lean`. The proof takes the source,
destination and authority resolved against the transaction's key and account
tables. It runs PCs 5183–5190 and the outer exit at PC 3798, obtains return
status zero, and proves the result of the loader's actual `pullAccounts`,
`bufferAfter` and `deserializeParameters`. The loader succeeds. For the accounts
looked up at the original source and destination slots, it proves, in natural
numbers,

```text
source_after + amount = source_before
destination_after = destination_before + amount
source_after + destination_after = source_before + destination_before
```

The key table is preserved. Both token accounts retain their lamports, owner
and executable flag. Every byte outside their two eight-byte amount fields
agrees with its original value, and every other complete transaction account
agrees with its original value.

The theorem has the following entry conditions.

* The aligned, contiguous ABI serializes exactly three resolved arguments.
  The transaction has at most 256 keys. Source and destination have distinct
  keys, contain 165 bytes each, are writable, and belong to the invoked
  program. The source's native tag byte at data offset 109 is zero.
* At PC 5183 the VM is in its outer frame, r1 points to the serialized input,
  r2 contains the amount, and r3 holds the source balance. The input region
  equals the original serialization. The source covers the amount and the
  stated supply invariant bounds the combined balances.
* Lamport amounts fit the loader's u64 fields, the authority's data length fits
  the runtime limit, and the allocation counter is within its transaction
  limit. These allow the theorem to establish writeback success directly.
  `ExitsIn.run` gives metered execution from this PC for any budget of at
  least nine CUs.

`AlignedInput.serialize_three` derives the descriptor and field bounds from
the serializer. Slot identity comes from `indexInTxn`. Distinct resolved keys
imply distinct slots even if their account data match. For each of the five
possible alias patterns of three positions, a repeated slot occupies an
eight-byte marker containing its first instruction position and shares that
position's VM metadata. A fresh slot gets a full record. The loader walks
those same slots and skips every repeat. A fresh authority keeps its original
bytes, including when its reference is read-only.

`AlignedOutput.roundtrip_three` proves that feeding the original serialized
buffer into the actual deserializer returns success and the entire original
transaction context. This holds for all five alias patterns, arbitrary access
flags and allocation-counter values, with the stated account count, length
and u64 bounds. It discharges the loader side of an unchanged-buffer path,
including a self-transfer once its execution-side frame is established.

The two VM amount addresses are input offsets `0xa0` and `0x29a8`. The
proof keeps the loader's 10 KiB reserve symbolic, proves the two translated
intervals disjoint, then uses byte-range frame lemmas to recover headers and
payloads. The field equations and account-frame result hold for arbitrary
input bytes satisfying the hypotheses. `hasTransferBlock_of_words` and
`hasTransferReturn_of_words` connect the decoding predicates to nine raw
words. The artifact script verifies their PCs, words and relocation
overlaps in the SHA-pinned ELF. A formal theorem about loading the complete
ELF remains open.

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
| Resolve two positions to the same physical account | `ResolvedAccount.same_slot`, `TxnCtx.instrAcct?_after_setDataFromSlice` |
| Recover a sliced header or payload across disjoint writes | `BytesAt.of_frame`, `BytesAt.readU64LE_eq` |
| Locate fresh records and identify the shared metadata and marker for each duplicate | `AlignedInput.serialize_three` |
| Apply one fixed-size data record, skip a duplicate, or compose three actual loader steps | `AlignedOutput.fresh`, `AlignedOutput.duplicate`, `AlignedOutput.three_steps` |
| Show that copying three unchanged accounts back preserves the entire transaction for any aliases | `AlignedOutput.roundtrip_three` |
| Derive the final account table for two distinct updates and an optionally aliased authority | `AlignedOutput.write_three` |

The optimized interpreter uses `storeLE64`. The theorem `storeLE64_eq_storeLE`
lets program proofs reason about its output using the byte-level `storeLE`
specification at any write width.

## Binary regressions

`Svm/Harness/PToken.lean` runs 112 concrete scenarios with flat copied input,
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
self-transfers, signing authorities that alias source or destination, frozen and mismatched-mint accounts, readonly and externally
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

The next obligation for an ordinary owner transfer is to start at the
entrypoint, derive the amount from the instruction bytes, and establish the
register, input-memory and sufficient-balance premises at PC 5183. This also
requires proving the mint, owner, signer and account-state checks that lead
there. Flat-mode traces of the pinned ELF take another path for both
concrete authority-alias cases. Their loader behavior is proven and their complete executions are
covered by regressions. The self-transfer program path, checked and delegated
transfers, multisig and the segmented and direct-mapped layouts also require
instruction-level proofs. For segmented layouts the next memory lemma must
relate each argument's region metadata and descriptor to its transaction slot.
Translation needs bounds against the current data length, and a growing write
also needs the reserved capacity. The final account frame must then pass
through `pullAccounts` for those descriptors.

A whole-program result additionally requires minting, burning, wrapped SOL
and account closure, initialization of supply and backing invariants, and
preservation across arbitrary committed histories. The machine-readable list
is in `examples/p-token/manifest.json`. Production-validator equivalence and
deployed-artifact identity remain separate obligations.
