# Rules that only reject

Replaying mainnet exercises what leaders packed and the cluster finalized.
A rule whose only job is to refuse a transaction or a block is never
exercised that way: on an accepted chain it does nothing.  This is the list
of those rules, whether the model has them, and what tests them.

"Rejected" for a transaction means it may not be in a block at all
(`TxnStage.rejected`); a block that contains one is invalid
(`SlotBank.commit` returns `Except.error .rejected`, with no bank). A transaction that fails later still pays its fee
and is part of the chain; those paths are covered by replay and are not
listed here.

Legend for "tested by": **pub** public fixtures (checked against Agave and
Firedancer), **gen** generated fixtures (see `scripts/check_generated.py` for validator replay), **mut** a
mutation of the rule was killed, **proof** a theorem, **self** a test of the
model against itself, **none**.

## Transactions

In the order `admitTxn` and `executeTxn` apply them
(Firedancer `fd_runtime_prepare_and_execute_txn`).

| Rule | Error | Model | Tested by |
|---|---|---|---|
| v1 transaction before `enable_tx_v1` | UnsupportedVersion (19) | yes | none: the gate is assumed active on mainnet, fixtures that disable it are skipped |
| Compute budget instructions: duplicate, malformed, limit out of range | DuplicateInstruction (31), InvalidLoadedAccountsDataSizeLimit (34), instruction error | yes | pub (69 + 17 fixtures with these two codes; 412 more are rejected with an instruction error, which I take to be malformed compute budget data but did not check), gen (`gen_txn.py`), mut |
| Rent sysvar missing; v0 transaction without slot hashes | AccountNotFound (3) | yes | none in the public set |
| Address lookup table: missing, wrong owner, bad data, index out of range, deactivated | 24, 25, 26, 27 | yes | pub (44 + 29 + 40 + 622 fixtures) |
| More than 64 accounts | TooManyAccountLocks (23) | yes | none: 64 keys only fit with a lookup table and no generator builds one; a mutant of this rule survives |
| An account named twice | AccountLoadedTwice (2) | yes | pub (47), gen |
| Blockhash not in the queue or too old; durable nonce absent, not writable, wrong owner, wrong state, already advanced, unauthorized | BlockhashNotFound (8) | yes | pub (504), gen (`gen_txn.py`: ages 149 to 152, every nonce condition), mut |
| Already processed (status cache) | AlreadyProcessed (7) | yes | proof (`Svm/Proof/StatusCache.lean`; over blocks `Svm/Proof/Replay.lean`), self (`svm-test mainnet-dup`); no external oracle, Firedancer's harnesses run without a status cache |
| A durable nonce used twice | BlockhashNotFound (8) | yes (the advanced nonce no longer matches) | proof for a transaction that failed (`Svm/Proof/Nonce.lean`) and for one that succeeded (`Svm/Proof/NonceSuccess.lean`, under the hypotheses listed in STATUS.md); replay also checks it after every nonce transaction; self (`mainnet-dup`: 158 copies); gen for the single-transaction case |
| Fee payer: missing, not a system account, a nonce account of the wrong size, cannot pay the fee, left rent paying | InvalidAccountForFee (6), InsufficientFundsForFee (5), InsufficientFundsForRent (32) | yes | pub (19 + 227), gen, mut |
| Fee payer not writable | AccountNotFound (3) | yes | none in the public set |
| Transaction signature verification | wire admission failure | yes on checked replay: every required static key must verify over the exact signed message slice | `Wire.VerifiedTxn.signer_verified`; independently signed legacy/v0/v1 vectors; second-signature mutation of a mainnet block (`scripts/test_wire.py`) |
| Malformed transaction bytes | wire admission failure | `Wire.parse` checks the packet bounds, canonical lengths, version, header, key and instruction indices, lookups, v1 config and exact end | wire rejection vectors; accepted packets also carry a proof that encoding the executed transaction reproduces the signed bytes |
| Bundles: a duplicate inside a bundle | AlreadyProcessed | **no** (bundles are not modelled) | n/a |

With `relax_fee_payer_constraint` a fee payer failure does not reject the
transaction but includes it without effect; that path is modelled and
covered by generated fixtures.

## Blocks: execution

| Rule | Model | Tested by |
|---|---|---|
| A rejected transaction makes the block invalid | yes (`executeBlockTxns` propagates the first commit error) | pub (`block` fixtures: `has_error`), gen (`gen_block.py`) |
| Block, vote and per-account compute limits; account data growth limit; slot-time reductions of the limits | yes (`CostTracker`, `SlotParams`) | `scripts/test_slot_limits.sh` (Firedancer's cost tracker and slot parameters, 26 880 cases), mut |
| Two transactions of one batch that lock the same account | **no**: the model has no entries or batches and runs transactions in order | n/a.  Not checked how Firedancer treats this; Agave rejects the block |
| Too many transactions, microblocks or writable accounts in a block | **no** | n/a |
| A transaction that cannot be loaded at all (`TXN_FAILED_TO_LOAD`) | partly: covered by the rejections above | pub |

## Blocks: structure and proof of history

None of this is in the model; a block is a list of transactions, a
blockhash and a footer.  Firedancer kills a block for (names from its
`DEAD_REASON` list): unparseable content, a short block, zero or too many
microblocks, entry hash mismatch, tick count and tick hash rules, wrong
hashes per tick, trailing entries, a bad block marker, missing or multiple
block headers and footers, entries after the footer, update-parent
mismatches and a dead parent. Transaction signature failure is checked separately, before execution.

## Blocks: the Alpenglow footer

| Rule | Model | Tested by |
|---|---|---|
| The footer's bank hash equals the executed one | this is the replay check itself | mainnet replay |
| Reward certificate is for the slot 8 back and after the migration slot | yes (`Alpenglow.plan`) | none |
| The epoch's reward budget exists in the inflation account | yes | none |
| Skip and notarization reward certificates name the same slot | **no**: the dump gives one merged certificate | n/a |
| Producer time within bounds of the parent's time | **no** | n/a |
| Certificate signatures, quorum stake, signer ranks within the validator set | **no** | n/a |
| A certificate for an epoch other than the current one | reported as a modelling gap, not decided | n/a |
| Genesis certificate out of order | **no** | n/a |

Address lookup tables are read from the parent slot's state (a table
created or extended in the current slot is then not found or too short).
Whether that gives the clients' result in every case, including the error
code, was not checked; no accepted block distinguishes it.

## What this means

* The transaction rules are the best covered: most have public fixtures and
  were mutation tested.  The gaps are the 64-account limit, the two
  `AccountNotFound` cases and `UnsupportedVersion`, all small.
* The status cache buckets by recent blockhash and keys by
  `BLAKE3("solana-tx-message-v1" || signedMessage)`. The hash has independent
  test vectors; full cache behavior has proofs but no fixture oracle.
* In checked replay signer privileges require verified signatures.
  The post-admission `Txn` interface used by synthetic fixtures and many
  proofs still assumes authentication. Account-lock ordering is assumed in both.
* Block structure and the footer's validity rules are almost entirely
  outside the model.  They matter for "this block would be rejected", not
  for "this accepted block has this effect".
