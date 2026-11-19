# P-token funds verification

Lean proves how the pinned p-token program changes bank accounts for two
successful transfer paths, including batches that reuse the same accounts.
It also proves a rollback property for every failed modeled transaction. **Whole-program no-loss-of-funds remains open.**

An additional theorem combines Carlo Collodel's any-input instruction proofs
with the arithmetic and flat copy-back used by the bank proof. For transfer,
mint, and burn, including their checked variants, it links the amount in the
submitted instruction to the buffer the executor actually deserializes.

| Case | Guarantee at the bank |
| --- | --- |
| Transfer between distinct accounts | The source loses exactly the requested amount and the destination gains it. Both keep every byte outside their amount fields and all metadata. All other token-program-owned accounts remain identical. [Owner transfer theorem](../Svm/Examples/PToken/OwnerBank.lean) |
| Self-transfer | Both instruction arguments resolve to the same physical account. All five VM stores land on the stack. Every token account and mint record retains its full value. [Self-transfer theorem](../Svm/Examples/PToken/SelfBank.lean) |
| Any transaction returning an error | Commit preserves the entire token-program-owned account map, including account existence and lamports. This includes failures after earlier instructions or CPI. [Rollback theorem](../Svm/Examples/PToken/BankLedger.lean) |
| Several transfers in one transaction | At every address, closing balance plus debits equals opening balance plus credits for each mint. Records keep their metadata and all bytes outside the amount field. A failure rolls back earlier instructions. [Batch theorem](../Svm/Examples/PToken/BatchBank.lean) · [Balance and byte-frame theorems](../Svm/Examples/PToken/TransferOrders.lean) |
| A finite sequence within a slot | Each tracked mint keeps its initial issued quantity, and its complete circulating balances sum to that quantity after the last commit. Each step is a covered transfer batch or an arbitrary failed transaction. [History theorem](../Svm/Examples/PToken/History.lean) |

The successful bank theorems cover funded tag-3 instructions with a
separate signing owner per instruction, sufficient compute, and the contiguous aligned ABI.
For a positive transfer between distinct accounts, the arithmetic bound
comes from the mint's complete initial holder inventory. The history theorem
carries that accounting forward as new holders receive tokens.

**Still open.** For the six transfer, mint and burn instructions, the next
step is to prove which bank accounts receive the values in the executor's
writeback buffer for every admitted account layout. The whole-program theorem
also needs to establish supply and wrapped SOL backing at initialization and
preserve them through the remaining instructions, memory modes, successful CPI
and slot transitions. [Remaining proof steps](#outstanding-proof-work)

Run `scripts/check_p_token.sh` from the repository root to check the Lean
proofs, audit their axioms, and run the binary regressions. The stricter
`scripts/check_p_token.sh --require-complete` exits with status 2 while
the whole-program theorem is open. [Pinned artifact and coverage manifest](../examples/p-token/manifest.json)

## Target and meaning

The target is the unmodified `spl_p_token-1.0.0.so` bundled in Agave at
`e2e0c9e72d848aa53cb4b4139ba81efb662fb92f`, SHA-256
`8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697`.
The gate checks the bundled artifact and the program returned by the modeled loader.
Its identity with the deployed mainnet program is still open. [Pinned Agave artifact](https://github.com/anza-xyz/agave/blob/e2e0c9e72d848aa53cb4b4139ba81efb662fb92f/program-binaries/src/programs/spl_p_token-1.0.0.so)

The locally available token source at `57bd873fdec3f6c7585068b190f6122e998cd4df`
helped identify the obligations. Source-to-binary reproducibility remains open.
The instruction proofs use the ELF words directly.

The whole-program target covers these properties.

* Transfers debit and credit exactly the same amount of the same mint.
* Authorized burns reduce account balances and mint supply equally.
* Authorized minting increases balances and supply equally.
* A debit requires the appropriate owner/delegate/multisig authorization,
  including the program's documented system-owner/incinerator exceptions.
* Non-native accounts cannot close with a positive token balance. Native
  closure returns the lamports, and native transfers preserve rent backing.
* Failed transactions commit no program writes, with explicit exceptions for
  transaction fees and durable nonce advancement.
* Initialization and all other instructions preserve the invariants needed by
  these properties, over arbitrary transaction sequences.

## Comparison with Carlo's branch

Carlo's `ptoken` commit `2f89efb` and this proof use the same p-token 1.0.0
ELF, SHA-256 `8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697`.
The branches differ in their VM interfaces. Carlo uses `BitVec 64` and passes
a loaded ELF to `bpfExecute`. Main uses `UInt64` and a cached `ReadyProgram`.
The shared arithmetic and copy-back lemmas elaborate in each environment.

| Question | Carlo's branch | Main's bank proof |
| --- | --- | --- |
| Which successful instructions and layouts? | 22 instruction models over well-formed aligned buffers. The account walk resolves duplicates and the authority proofs include delegates and multisigs where applicable. Seven rent-dependent models restrict the exemption threshold to 1.0 or 2.0. | Funded ordinary tag-3 transfers and self-transfers with a separate signing owner in the flat ABI. The VM proof establishes success and exact cost under its path preconditions. |
| What do the balance equations say? | The any-input transfer equations describe the two endpoint words modulo `2^64`. The earlier fixed-layout transfer theorems also preserve a bounded natural-number total. Mint checks the supply addition and burn checks the holder debit. | Exact debits and credits over natural numbers. A complete holder inventory supplies the bound for an unchecked credit. |
| What reaches the bank? | The any-input executor result derives entry and well-formed serialization for a successful call. Its transfer conclusion observes serialized records. | Byte and metadata frames at bank addresses, preservation of bystanders, exact net balances over finite transfer batches, and rollback of every failed modeled transaction. |
| What connects the binary? | A literal ELF, loader result and listing, with compiled Lean evaluation for large concrete certificates. | Kernel-audited symbolic theorems for matching loaded code. The artifact gate checks that the shipped ELF satisfies the code predicates. |

The independent results and their assumptions are in
[Carlo's instruction inventory](https://github.com/two-heart/lean-svm/blob/2f89efb2954c59f536e42fec6779cb08518cdf85/Svm/Examples/PTokenAny.lean),
[his executor theorem](https://github.com/two-heart/lean-svm/blob/2f89efb2954c59f536e42fec6779cb08518cdf85/Svm/Examples/PTokenAny/Executor.lean)
and [the bounded fixed-layout results](https://github.com/two-heart/lean-svm/blob/2f89efb2954c59f536e42fec6779cb08518cdf85/Svm/Examples/PToken.lean).

### Combined executor result

`FundsInstruction.executed` starts with an actual successful `bpfExecute`
on Carlo's model, the wire opcode and at least eight amount bytes following
it. It proves that the serializer delivered those bytes, identifies the
actual VM exit, and proves the following for the buffer that successful
deserialization used to produce the returned transaction context.

* **Transfer and TransferChecked.** The authority predicate holds and success
  implies sufficient funds at the source. When the two ABI positions resolve
  to the same record its balance stays unchanged, with no inventory bound.
  For distinct records whose opening sum fits in 64 bits, the source loses
  exactly the requested amount and the destination gains it.
* **MintTo and MintToChecked.** The mint authority approved. If the opening
  holder balance is at most the issued supply, the holder and mint supply
  both increase by exactly the wire amount. The program's own supply check
  supplies the remaining headroom.
* **Burn and BurnChecked.** Carlo's burn authority predicate holds, including
  its system-owner and incinerator exception. Under the same holder bound,
  the holder and mint supply both decrease by exactly the wire amount.

The executor assumes the flat aligned input, the default heap, bounded input
sizes, and features that produce the proved program. The transfer funding
and output-length checks are proved from the handlers. Copy-back uses the
actual serializer descriptor and final VM region. Main's
`SupplyAccounted.pair_bound` and `SupplyAccounted.balance_le_issued` derive
the arithmetic bounds for named bank holdings, including an absent holder
with a zero balance. To apply those bank facts to *every* layout requires
a proof that each parsed record represents its intended transaction key and
mint. The other missing link is a frame for deserialization and bank commit
at those keys, including other loaded accounts, delegates' allowance fields
and native lamports. The general six-instruction result ends at writeback.

Reproduce the comparison from main with a checkout of Carlo's revision.
The optional gate builds his handler proofs, compiles the two shared helper
sources against his model, checks the combined theorem's axiom dependencies
and compares the ELF literal to the pinned binary byte for byte. It also
checks that the branch's account loader and verifier select the certified
image. The combined proof inherits compiled certificates for alignment,
the ELF listing, call targets and the loaded version. Main's bank proof
continues to pass its core-only axiom audit.

```sh
git worktree add --detach ../svm-lean-carlo 2f89efb2954c59f536e42fec6779cb08518cdf85
scripts/p_token/check_carlo.sh ../svm-lean-carlo
```

The combined statement is in [RuntimeFunds.lean](../examples/p-token/Carlo/RuntimeFunds.lean).
The shared lemmas are in [WordBalance.lean](../Svm/Proof/WordBalance.lean)
and [FlatWriteback.lean](../Svm/Proof/FlatWriteback.lean).

## Checked results on main

The statements below use the original instruction semantics and the modeled
runtime's `bpfExecute`. The entrypoint is PC 225. The signer, amount, mint,
owner and balances are read from the loader's serialization. The authority
can have arbitrary data within the runtime limit, except the 355-byte multisig
layout. The proof derives the location of the nine instruction bytes from
the padded authority length.

| Path | Lean result |
| --- | --- |
| Positive ordinary transfer | `OwnerTransfer.execute` proves successful return and writeback in 76 VM compute units plus heap setup. The final source and destination slots reflect the exact debit and credit. |
| Zero ordinary transfer | `OwnerTransfer.execute_zero` proves successful return with the entire original transaction context in 94 VM compute units plus heap setup. The program checks both runtime account owners against the token program ID. This result holds independently of supply and the allocation counter. |
| Self-transfer, positive or zero | `SelfTransfer.execute` returns the identical full transaction context in 125 or 124 VM units plus heap setup. All five stores resolve to the stack. |
| Insufficient funds | `OwnerTransfer.rejection_guards` proves that the VM reaches PC 5078 after 36 instructions with its original memory and call frames. |
| Sufficient funds, missing owner signature | The same theorem reaches PC 6159 after 66 instructions with its original memory and call frames, including for a zero request. Both rejection statements end at the handler entry. |

The distinct-account execution theorems cover the ordinary tag-3 instruction with exactly three
resolved arguments in distinct transaction slots. Source and destination have
distinct keys, the same mint and initialized, writable, program-owned 165-byte
accounts. The source identifies the supplied authority as owner, has its delegate
tag byte clear and has a non-native source tag. The runtime uses the contiguous,
aligned ABI, up to 256 transaction keys, representable account lengths and
lamports, a permitted heap and sufficient compute. Positive and zero success
both require the authority's signer privilege. Zero success additionally uses
the canonical token program ID.

For positive transfers the source must cover the request and the allocation
counter must be in bounds. The supply hypothesis is
`source + destination + rest = supply` in natural numbers, with `supply` a
64-bit value. It rules out overflow in the destination credit. The bank proof
derives this bound from a complete holder inventory. Establishing that
inventory at mint initialization is still open.
For the balances read back from the final transaction accounts, Lean proves

```text
source_after + amount = source_before
destination_after = destination_before + amount
source_after + destination_after = source_before + destination_before
```

The two amount fields are at input offsets `0xa0` and `0x29a8`. The proof
derives their nonoverlap from the serialized layout, translates the actual
loads and stores, and identifies their transaction slots through writeback.
Every byte outside the two eight-byte fields is preserved. Both accounts
keep their lamports, owner and executable flag. The key table and every other
transaction account stay equal to their originals.

### Dispatch and the instruction stack

`OwnerTransfer.topLevel` and `OwnerTransfer.topLevel_zero` follow
`executeTopLevel` through trace insertion, stack push, loader image
selection, VM execution and the lamport check on pop. They require room
for the top-level instruction, an empty incoming stack and an environment
that selects the matching non-deprecated image. The runtime clears return
data and can mark the instructions sysvar. Lean proves this two-byte sysvar
write preserves holdings for every mint, even if that key is loaded. The
positive receipt frames all other accounts relative to the start of BPF
execution and gives the exact eight-byte write allowance for each endpoint.
The zero result returns precisely the post-mark account table.

### A transfer in the bank

`SingleOwnerCall.outcome` follows a single compiled transfer through actual
transaction admission, fee payment, privilege resolution, loading, instruction
execution, post-execution checks and `SlotBank.commit`. If the transaction
returns an error, every token-program-owned account is preserved. If it
succeeds, the two named bank accounts reflect exactly the requested debit and
credit. Both retain all metadata and every byte outside their amount fields.
Every other token-program-owned account is identical at its bank address.
The result also gives the exact compute charge and an empty modeling-gap field.

The input bank stores positive-lamport accounts. The instruction is the
covered canonical owner transfer described above and has enough compute and
source funds. For a positive amount, the arithmetic bound comes from a
complete accounting of the transferred mint in the bank. The supplied
`OwnerInvocation` describes the call at the image selected by the loader.
It contains no execution postcondition. The fee payer may be the signing
authority, and the transaction may load the instructions sysvar.

`SingleOwnerCall.preserves_supply` transports a complete accounting for
**any** mint through either outcome. Its inventory grows by at most the
source and destination keys so that a recipient with no previous tokens can
become a holder. Frozen accounts and holders outside the transaction count
towards circulating supply. The mint record itself stays unchanged.

### A self-transfer in the bank

`SingleSelfCall.outcome` covers one compiled tag-3 instruction whose source
and destination name the same transaction slot, with a separate signing owner.
For a funded request, success and rollback preserve the complete bank view
of every non-system program. Every token account and mint therefore keeps
its bytes, lamports, metadata and existence. This result needs neither a
mint inventory nor writability of the token account. Both native and
non-native flag values take this path.

The source is an initialized 165-byte account owned by the token program.
Its owner key matches the signing authority and its delegate tag byte differs
from one. The authority's admissible data length differs from 355 bytes.
The same flat ABI, selected v0 image and canonical bank conditions apply.
The program returns the full original context at BPF writeback. At top-level
return, the runtime retains its trace and instructions-sysvar update.

The serializer emits one full token record and a duplicate marker.
`SelfTransfer.reaches_alias` follows 66 instructions from PC 225 through the
pointer comparison at PC 387. The stack word at offset 2032 contains the
original token record pointer and the authority occupies the adjacent word
at 2040. The remaining balance, signer and runtime owner checks return
success. All five stores resolve to in-bounds stack intervals. The account
input and allocation counter stay identical through deserialization.

### Several transfers in one transaction

`TransferBatchCall.outcome` follows the actual instruction loop and bank
commit for any list of covered owner transfers and self-transfers within
the transaction's compute and trace limits. Different instructions can
use different owners and mints. A later instruction can spend an earlier
credit. Each order is tied to the compiled instruction's wire amount,
resolved addresses and signer privileges. `TransferBatchCall.authorized` proves
that each source names the signing authority in its owner field at the time
of that instruction.

On success, for every mint and address, Lean proves the natural-number equation

```text
closing balance + sum of debits = opening balance + sum of credits
```

A self-transfer contributes zero to both sums. Every token-owned account
keeps its existence, lamports, owner, executable flag, data length and all
bytes outside the eight-byte amount field. An address outside all distinct
transfer endpoints keeps the entire record. The remaining compute units
equal the initial budget minus the sum of the actual instruction charges,
including heap setup at each invocation. On error the entire token-owned
account map equals its original value.

The proof needs a live starting bank, sufficient funds when each instruction
is reached, and one complete initial inventory for each tracked mint. Each
positive distinct-account transfer must use a tracked mint. It derives
the intermediate inventories and the credit bound after every instruction.
`Admitted.programView` reads writable accounts from the current table and
all other keys from the bank. The instructions-sysvar marker is read-only
at commit. The proof checks that each token-owned account in the final view
still has lamports before identifying it with the stored bank account.
[Transaction view](../Svm/Proof/TransactionView.lean) · [Instruction loop](../Svm/Proof/InstructionHistory.lean)

#### Applying the batch theorem

Give `checkTransferBatch bank tx quantities orders` the expected ordered list.
Use `TransferOrder.transfer mint source destination amount` for distinct
accounts and `TransferOrder.selfTransfer account amount` for a self-transfer.
The checker resolves the transaction's actual account slots, reads the wire
amount and signer flags, checks the selected image's code predicate and
follows the instruction loop to obtain each subsequent starting balance.
On acceptance, `checkTransferBatch_sound` gives the bank conclusion from
bank liveness and the tracked mints' initial supply accounting. For a slot
history, `CoveredTxn.of_checked` constructs the transaction step directly.
A declined check means that the proposed orders did not meet these
preconditions. Any transaction that actually returns an error is covered by
the independent rollback theorem. [Checker and soundness theorem](../Svm/Examples/PToken/BatchCheck.lean)

For a successful receipt, a proof of the net balance equation for a chosen
`mint` and `address` takes four lines. Here `accepted` is the positive checker
result, `live` and `initial` describe the starting bank, and `ok` says the
actual transaction returned no error.

```lean
have effects := checkTransferBatch_sound accepted live initial
dsimp only at effects
rw [ok] at effects
exact effects.balance mint address
```

### A sequence of bank transactions

`Ledger.executeBlockTxns_preserves` follows the real `executeBlockTxns`
loop for any finite list. Each transaction runs against the bank produced by
its predecessors. The list can mix the covered transfer batches, individual self-transfers or distinct-account
transfers, and **any transaction that errors**, including a
failure after earlier instructions have written accounts.

Choose the mints and their issued quantities in the initial bank. For each
chosen mint establish a complete, duplicate-free inventory of nonzero holders
whose sum equals that quantity. Each successful positive transfer between
distinct accounts must name a tracked mint. Its arithmetic bound then
follows from the preceding commit. New holders can join the inventory.
`BalancesAccounted.balance_sum` gives a complete final inventory whose
circulating balance equals the original issued quantity in natural numbers.

The starting bank stores only positive-lamport accounts.
`SlotBank.Live.commit` proves this convention survives every kind of commit.
The theorem covers the transaction loop within a slot. Slot preparation,
finalization and successful transactions with other instruction classes remain open.

### Every failed transaction

`Ledger.failed_txn_accounts` covers the real `executeTxn` followed by
`SlotBank.commit`. For **any** transaction returning an error, the complete
set of token-program-owned accounts is identical at every bank address.
This includes account existence, bytes, owner, executable flag and lamports.
The theorem permits any instruction, account aliases, CPI or mapping mode.
It covers loading errors, partial writes, later instruction failures and
post-execution errors. The runtime can charge fees and advance durable
nonces because admission proves that both affected accounts are system-owned.
The proof also covers a nonce account that pays its own fee.

`Ledger.SupplyAccounted` ties the supply in the mint record to a
duplicate-free enumeration that contains every address with a nonzero
balance of that mint. `Ledger.failed_txn_supply` proves that this invariant
holds after a failed transaction exactly when it held before. The transfer and self-transfer
theorems cover the successful instruction classes described above.
Establishment at mint initialization remains open.

### Holdings over the account table

`OwnerTransfer.execute_conserves` counts tokens from the actual account
table before and after execution. It includes initialized and frozen
165-byte accounts belonging to the program and counts each transaction
slot once. For a funded positive transfer, if the loaded accounts' total
for the transferred mint fits in 64 bits, **every mint has the same total
after writeback**. The caller supplies neither a numerical supply nor a
remainder for other slots. The proof derives the bound on the two balances
from their membership in this table. The theorem measures the accounts
loaded by the transaction. A bank-wide supply invariant must also account
for holdings at other keys.

### Memory, aliasing and runtime components

* `FlatTransfer.resolved_writeback` also works independently from PC 5183.
  Its nine-instruction suffix permits the authority to alias either token
  account when the suffix's entry conditions hold. The binary uses different
  entry paths for those aliases.
* `AlignedInput.serialize_call` locates the instruction trailer and represents
  fresh records and eight-byte duplicate markers for all five alias patterns
  among three positions. Slot identity is `indexInTxn`. A duplicate points
  to the first position's metadata. `AlignedOutput.roundtrip_three` proves
  that writing back the original buffer restores the entire original
  transaction for every pattern, under the loader's representability bounds.
* `Accounting.lean` proves mathematical balance and supply equations for
  transfers, minting and burning, and arithmetic for native backing and
  closing. A checked arithmetic example shows how an out-of-invariant
  destination balance can wrap.
* `Runtime.lean` proves lamport conservation from a successful runtime
  frame balance check. The stronger bank rollback theorem above uses the
  transaction-admission and durable-nonce proofs from main.

The artifact gate verifies the SHA-256, loads and verifies the ELF in the
modeled runtime, and evaluates both code predicates used by the theorems.
It compares 236 distinct instruction words, including the high words of double-word
immediates, before and after relocation. This link to the particular ELF is an
executable check. The symbolic execution and account conclusions are Lean
theorems about every loaded program satisfying the corresponding predicate. The proof gate
also rejects any axiom in the entrypoint execution and rejection theorems
outside `propext`, `Classical.choice` and `Quot.sound`.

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
| Match loaded instruction words and compose bounded traces at a semantic cut point | `CodeBlock.Matches.fetch`, `sbpf_path`, `Machine.Steps.then_exit`, `RunsTo.bind` |
| Derive VM reads of nested or unaligned fields and four-word public keys | `BytesAt.nested`, `FlatInput.read_slice`, `Memory.ReadSlice.pubkey` |
| Read the instruction length, bytes, and fresh signer flags relative to the actual account layout | `AlignedInput.serialize_call`, `AlignedInput.word_align8` |
| Lift a balanced BPF result through loader dispatch, stack push and stack pop | `executeTopLevel_bpf_ok`, `TxnCtx.bpfTopLevel_agrees` |
| Lift execution from VM initialization to a metered loader outcome | `bpfExecute_of_exits`, `bpfReturn_ok` |
| Restrict a verified write footprint to account coordinates and retain an untouched field | `ByteFrame.extract`, `ByteFrame.keep` |
| Project an admitted transaction slot through bank writeback and zero-lamport deletion | `SlotBank.commit_success_at`, `Admitted.Successful.commit_unchanged_key` |
| Relate an in-flight writable slot to its bank address across instructions and successful commit | `Admitted.programView_at`, `Admitted.programView_mark`, `Admitted.Successful.commitView` |
| Carry an invariant and the compute budget along the actual instruction loop | `EveryInstruction.preserves` |
| Compose write footprints at a fixed bank address | `ByteFrame.trans`, `AccountDataFrame.trans` |
| Carry a bank invariant across the actual transaction loop | `EveryTxn.preserves`, `SlotBank.Live.commit` |
| Transport a change at two named keys through a finite inventory | `AccountTable.total_two_keys`, `AccountTable.insertKey` |
| Derive the change in a table-wide total from two slots and a frame for other slots | `AccountTable.pair_le_total`, `AccountTable.total_after_two` |
| Resolve a stack local and preserve an adjacent word through a store | `Memory.translate_first_stack`, `Memory.StackWord.read`, `Memory.StackWord.store_away` |
| Carry unchanged account memory and allocation state across scratch writes | `Memory.StackOnly.store`, `Memory.StackOnly.input`, `Memory.StackOnly.resizeDelta` |
| Step a load at a negative frame offset or a translated store | `exec_load_of_read`, `exec_store_translated` |
| Lift a read-only instruction account table to every non-system bank view | `Admitted.Successful.commit_unchanged_program` |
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

`scripts/p_token/CheckBank.lean` executes the pinned ELF in complete bank
transactions. Its eight cases check positive and zero requests with distinct or
shared endpoints, two successful transfers in one transaction, and rollback
when a second transfer fails. A five-instruction batch has two signing owners,
spends from an initially empty recipient, revisits both endpoints, and
includes a self-transfer and a zero transfer. Its six-instruction variant
fails on the last transfer and checks rollback of all prior writes. The
coverage checker accepts the successful batch, and rejects changed recipients,
wrong amounts, missing authority signatures, untracked positive transfers
and the unfunded final order.
A zero transfer also passes with an empty set of tracked mints.
A four-transaction sequence checks a transfer,
a self-transfer, insufficient funds and a later successful transfer against the
preceding bank. The fee payer
is the authority, the destination initially holds zero, and a frozen holder
at an unloaded key accounts for the rest of the minted supply.

`Svm/Harness/PToken.lean` runs 117 concrete scenarios with flat copied input,
segmented copied account data, and segmented directly mapped account data.
The last profile also enables direct account pointers. The middle profile
enables virtual-address adjustment to exercise separate account-data regions.
The harness uses the runtime loader, verifier, entrypoint, account
serialization/deserialization, and top-level execution. The profiles include
the SVM's assumed feature baseline, v0 reenablement, instruction-data offset,
and the general sysvar syscall. The profiles use explicit feature lists.
Rent is supplied with
3480 lamports/byte-year and a 2.0 exemption threshold.

The tests include transfer/checked transfer, burn/checked burn, mint/checked
mint, missing signatures, wrong authorities, delegate allowance exhaustion,
self-transfers, signing authorities that alias source or destination, frozen and mismatched-mint accounts, readonly and externally
owned accounts, truncated data, authority lengths across padding boundaries, CU exhaustion, native transfer/synchronization,
and account closure. Every successful case checks complete account bytes,
lamports, owner, executable status, unchanged accounts, and total instruction
lamports. Rejection tests check exact instruction errors. The separate
failed-commit theorem covers committed state. A reference-validator
comparison of these p-token fixtures remains open.

As a non-vacuity check on the test harness, replacing the destination ADD
instruction with SUB in a temporary copy of the ELF causes 33 cases to fail,
including concrete balance mismatches in each account-mapping mode.
`scripts/p_token/check_mutation.py` reproduces this check.

The diagnostic harness can print the instructions for a concrete transfer.

```sh
.lake/build/bin/p-token-check --trace transfer/false/10/20/4
.lake/build/bin/p-token-check --trace native/sync-donation
```

## Outstanding proof work

### From the six instruction proofs to bank balances

`FundsInstruction.executed` identifies the buffer consumed by successful
deserialization. The next theorem must relate values in that buffer to named
accounts in the returned transaction context and the committed bank. [Combined executor theorem](../examples/p-token/Carlo/RuntimeFunds.lean)

1. **Resolve every instruction position to a transaction slot.** Generalize
   `AlignedInput.serialize_three` by following the serializer's first-seen
   table over an arbitrary admitted account list. Show that each parsed record
   describes the account and key at `indexInTxn`. The 256-key bound justifies
   the serializer's `indexInTxn % 256` lookup. Duplicates must resolve to the
   first full record for their slot, and distinct full records must occupy
   disjoint byte ranges. The same proof must cover an authority sharing either
   endpoint, all three roles sharing one slot, and extra multisig signers. [Account references](../Svm/Proof/AccountRefs.lean) · [Aligned input](../Svm/Proof/AlignedInput.lean)
2. **Prove what writeback changes in each slot.** Derive the permitted byte
   changes from each handler's VM writes. Generalize the flat deserializer
   lemmas to show that it applies each changed record once and skips every
   duplicate. Identify the resulting data, length, owner and lamports.
   Prove that every byte and metadata field outside the instruction's effects
   survives, including on other loaded accounts. [Aligned output](../Svm/Proof/AlignedOutput.lean) · [Byte frames](../Svm/Proof/ByteFrame.lean)
3. **Apply the handler proofs to the VM on main.** Port them to main's executor
   or prove that the two VMs agree on the instructions, metering, syscalls
   and memory effects used by these runs. Give a kernel-checked proof that
   loading and relocating the pinned ELF under the stated features yields the
   required code and read-only data in the `ReadyProgram` selected at dispatch.
   The current executable check on main verifies the owner-transfer and
   self-transfer code predicates. [Program loader](../Svm/Spec/Runtime/ProgramLoad.lean) · [Loaded-image check](../scripts/p_token/CheckLoaded.lean)
4. **Prove the bank effect for each of the six instructions.** Tie the mint,
   owner, delegate allowance and multisig threshold to the resolved accounts
   and their effective signer and writable privileges. Include allowance
   updates and the burn handler's system-owner and incinerator exceptions.
   Use `SupplyAccounted.pair_bound` for distinct holders of the same non-native
   mint and `SupplyAccounted.balance_le_issued` for mint and
   burn. Count a self-transfer's holder once. Carry the exact changes for the
   submitted amount through `executeTopLevel`, `executeTxn` and `SlotBank.commit`,
   preserving all token accounts outside those effects. [Transfer bound](../Svm/Examples/PToken/LedgerTransfer.lean) · [Mint and burn bound](../Svm/Examples/PToken/BankLedger.lean)

### From bank balances to the whole-program theorem

* **Segmented and directly mapped inputs.** Prove the same slot and writeback
  results for segmented copied data and for direct mapping. Tie each account
  descriptor to its physical slot. Reads must fit the current data length.
  A growing store must satisfy writability, reserved-capacity and allocation
  bounds. Follow the resulting bytes and lengths through `pullAccounts` and
  deserialization. [Memory translation](../Svm/Proof/Memory.lean) · [Account regions](../Svm/Spec/Runtime/AccountRegions.lean)
* **Supply from initialization and all instruction tags.** Use the account
  lifecycle to prove that a new non-native mint starts with zero supply and
  no positive holders. Maintain a complete inventory as accounts open, close
  or are reused, counting frozen and unloaded holders once per bank key.
  Update issued supply on mint and burn. For approve, revoke, set-authority
  and freeze/thaw, prove authorization, the exact permission change and
  preservation of holdings. Cover the remaining dispatch cases, including multisig
  initialization, conversions, p-token's own batch instruction, truncated
  inputs and unknown tags. Prove the effect or rejection of each. [Instruction coverage](#comparison-with-carlos-branch) · [Bank accounting](../Svm/Examples/PToken/BankLedger.lean)
* **Wrapped SOL and closure.** Show that a live native account's lamports
  cover its recorded reserve plus its token amount. A direct lamport deposit
  can leave a surplus until `SyncNative` restores equality. Prove the bank
  effects of native transfers, excess-lamport withdrawals and unwrap under
  the supported rent parameters. For close, derive the bound for the exact
  lamport credit to the recipient, account for deletion at zero lamports, and
  prove that non-native closure requires a zero token balance. [Backing and closure arithmetic](../Svm/Examples/PToken/Accounting.lean)
* **Mixed transactions and slot boundaries.** Compose the effects through
  other programs' instructions and successful cross-program invocations,
  including inherited signer privileges and validated program-derived signers.
  Reuse `failed_txn_accounts` for every transaction error. Extend
  `executeBlockTxns_preserves` beyond
  its `CoveredTxn` premise and through slot preparation and finalization.
  Starting from an accounted bank, every committed token debit or credit must
  have an authorized cause, and each non-native mint's holdings must sum to its
  current issued supply. [History theorem](../Svm/Examples/PToken/History.lean)

**Rejection and deployment claims.** To establish the exact insufficient-funds
and missing-signature errors, follow `rejection_guards` through logging and
runtime error translation. Rollback already covers every returned transaction
error. A claim about mainnet also requires deployed-image identity and
equivalence to the production validator for the execution modes in scope.
[Rejection prefixes](../Svm/Examples/PToken/OwnerTransfer.lean) · [Coverage manifest](../examples/p-token/manifest.json)
