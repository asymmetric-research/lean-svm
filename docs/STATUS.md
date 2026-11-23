# Status

What the model covers, how it is tested, and what the tests do not see.
Commits of the reference implementation and of the public fixtures are in
`PINS`; milestones are in the README, the original design in `PLAN.md`.

## Conformance

All numbers are fixtures or cases with 0 mismatches against Firedancer.

| Area | Oracle | Result |
|---|---|---|
| sBPF v0-v3 decode, verifier, interpreter, compute units | Firedancer `instr_test` vectors | 2827 / 2827 |
| same, multi-instruction programs, calls, CU exhaustion | differential vs. Firedancer's VM (`scripts/vmdiff.sh`) | 380 000 random programs |
| Input serialization (all ABIs and feature modes) | `vm_serialization` fixtures | 1000 / 1000 |
| ELF loader (lenient v0-v2 and strict v3), incl. error codes | `elf_loader` fixtures | 1955 / 1955 |
| Syscalls: logging, memory ops, hashes, PDA, sysvars, return data, stack height, alloc, CPI, sibling instruction; secp256k1 recover, curve25519 and ristretto group operations, BN254 (add, multiply, pairing check, compression), Poseidon, BLS12-381 (group operations, decompression, pairing) | `syscall` fixtures | 7571 match, 5 skipped (missing epoch stake data) |
| Program execution: load, verify, serialize, run, deserialize, account rules, CPI | `instr/vm-programs` | 3342 match, 59 skipped (unmodelled) |
| System program (incl. durable nonces) | `instr/system` | 7400 / 7400 |
| Upgradeable loader: buffers, deploy, upgrade, authorities, close, extend | `instr/bpf-loader-v3` | 2850 / 2850 |
| Vote program: tower votes in all encodings, authorization (with BLS proof of possession), commission, collectors, withdraw | `instr/vote` | 8486 / 8486 |
| Compute budget program, loader dispatch | `instr/{compute-budget,bpf-loader,bpf-loader-v2,bpf-loader-v4,unknown}` | 2690 / 2690 |
| Transactions: compute budget, fees, lookup tables, age and durable nonces, fee payer, loading limits, execution, rent-state and balance checks, rollback accounts | `txn` fixtures | 7727 match, 9 skipped (unmodelled) |
| Signature precompiles (ed25519, secp256k1, secp256r1), curve arithmetic in pure Lean | `instr/precompile` | 19 292 / 19 292 |
| CPI and program execution in the three account-mapping modes; loader instructions that get past their first check | generated, Firedancer as oracle (`scripts/gen_oracles.sh`), 35 948 fixtures | 35 948 / 35 948 |
| Native ZK ElGamal: close context state and verify all twelve proof types, inline or from an account | `instr/zk_sdk` fixtures | 3124 / 3124 |
| Blocks: slot sysvars, transaction commit, cost limits, leader schedule, fee payout, accounts lattice hash, bank hash | `block` fixtures | 607 match, 4 skipped (baseline) |
| Epoch rollover and resumed partitioned rewards on the model's carried bank | `Svm/Test/data/epoch/{epoch,resume}` | four Firedancer bank hashes, capitalization and reward sysvar observations per chain |
| Slot-time reductions and cost admission: delayed activation, warmup epochs, all gate combinations, custom genesis durations, 100M scaling and exact limit boundaries | Firedancer's slot-parameter lookup and cost tracker (`scripts/test_slot_limits.sh`) | 26 880 / 26 880 |
| Vote program past its first checks: towers built from a slot history, every instruction, three feature sets | generated, Firedancer as oracle (`gen_vote.py`), 27 000 fixtures | 26 628 match, 372 skipped (V5 vote state) |
| Per-slot bookkeeping in other states: fee rate, sysvar balances and contents, missing sysvars, leader accounts | generated, Firedancer as oracle (`gen_block.py`), 6300 fixtures | 5679 match, 621 skipped (596 unmodelled, 25 baseline) |
| Two slots in a row: the model's state after a public block is the input of a second block that Firedancer executes | generated (`gen_chain.py`), 535 fixtures | 535 / 535 |
| Curve syscalls at the edges of the point encodings (BN254, BLS12-381, curve25519) | generated (`gen_curve.py`), 3000 fixtures | 3000 / 3000 |
| secp256r1 curve syscalls (validate, add, subtract, multiply, multiscalar multiplication, decompress), both byte orders, with and without `secp256r1_syscall_enabled`: infinity, coordinates of p or more, points off the curve, every compressed tag, scalars at the group order | generated (`gen_curve.py`, `GEN_CURVE_KINDS=p256`), 8000 fixtures | 8000 / 8000 |
| Modular exponentiation syscall: arithmetic, padded encodings, CU boundaries, memory faults and output aliasing | generated (`gen_big_mod_exp.py`), Firedancer as oracle | 1220 / 1220, none skipped |
| Transaction rules at their boundaries: fee payer, blockhash age, durable nonces and their rollback, compute budget | generated (`gen_txn.py`), 6000 fixtures | 6000 / 6000 |
| Mainnet transactions: every transaction of slots 459 690 635 to 459 691 200 (567 slots after a snapshot), dumped by Firedancer during a backtest whose bank hashes all matched | Firedancer `[capture] dump_txn_as_fixture` on a mainnet ledger, 360 108 fixtures | 360 108 / 360 108, none skipped |
| Mainnet blocks: every block of slots 459 690 635 to 459 691 200 with its Alpenglow footer (562 blocks, 359 347 transactions), each from the accounts Firedancer had before the block | the bank hash the cluster agreed on (`svm-test mainnet`, block dumps made with `tools/fd_oracle/replay_dump.patch`) | 562 / 562 bank hashes, none skipped |
| The same 562 blocks as one chain: only the first starts from Firedancer's accounts, each later block runs on the state the model left, and the model's accounts are compared with the dump's wherever they overlap | the bank hash the cluster agreed on (`svm-test mainnet-chain`) | 562 / 562 bank hashes; no account, capitalization or lattice hash difference before any block |
| All of the above (except vote and blocks) with the mainnet feature set | public and generated fixtures re-run through Firedancer, 36 917 fixtures | 36 917 / 36 917 |

`Svm/Conformance/Observable.lean` defines what each fixture can distinguish.
Instruction effects include the error code, CU left, the return-data hash and
each input account in order. Syscall effects distinguish fault classes and
compare numeric codes only for instruction errors. Transactions distinguish
rejection from inclusion and compare fees, writable accounts and rollback
accounts separately. Blocks compare rejection or the committed bank hash and
capitalization, plus cost, stake delegations and leader schedule when reported.

A modelling gap is not a failed instruction or a rejected block:
`InstrOutcome.result` carries `Completion.gap`, `executeTxn` returns
`Except Gap TxnOutcome`, and `BlockResult` distinguishes `Halt.gap` from
`Halt.failed`. For example, V5 vote state and `UpdateLocation` are gaps.
Epoch rollover models feature activation, stake history, validator snapshots
and partitioned rewards; a sparse capture can still lack the inputs to roll
over or resume a distribution. The harness reports gaps as skipped, separately
from fixtures outside the feature baseline or without usable effects.

The elliptic curve arithmetic is written out in Lean (`Svm/Spec/Crypto`):
Ed25519 and Ristretto, secp256k1 and secp256r1, BN254 and BLS12-381 with
their pairings, Poseidon, and hashing to the BLS12-381 `G2` group.  It
favours clarity over speed (affine coordinates, natural numbers).  The
BLS12-381 pairing is `blst`'s, which is the cube of the textbook reduced
pairing; hash-to-curve was checked against `blst` directly.

The block model takes the stakes the leader schedule is drawn from as an
input.  Address lookup tables are read from the state the parent slot
left, so a table extension takes effect in the next slot; the block
fixtures do not exercise this (their harness makes the bank its own
parent).  Program data is read from the current state and refused if it
was deployed in the current slot.
`executeBlocks` chains blocks across slots, including epoch transitions when
the required inputs are available. The Firedancer runtime fixtures omit
ledger footers. For these fixtures, `gen_chain.py` gives the model's post-state
to Firedancer as the next block's pre-state. `svm-test chain` prepares the
child bank, executes its transactions, and compares its finalized bank hash
with Firedancer's (535 pairs match). The second block runs with an
empty status cache, as Firedancer ran it (the dump does not carry the
cache, and the generator reuses the first block's transactions).

Slot cost limits use the effective 400/350/300/250/200 ms parameters.
Reduction gates take effect at the next epoch boundary; `FeatureSet.activationSlot`
supplies their activation history (fixture feature lists activate at zero).
The 100M feature scales block and writable-account compute limits only.
`scripts/test_slot_limits.sh <firedancer>` compiles the reference C functions,
compares their parameters and cost-admission decisions, and checks that
`SlotBank.commit` enforces the selected block limit. It also runs in `scripts/test.sh`.
The oracle detects mutations that remove the epoch delay, make commit use
the default limits, or incorrectly apply 100M scaling to the data-size limit.

### Mainnet replay

The historical 562-block and longer runs reported above checked execution
after admission. Checked replay now also requires `block-<slot>.wire`,
which the capture patch writes directly from the packets. Before preparing
a bank, replay parses each packet, checks every signature and cross-checks
the transaction and all signatures against the block context. A failure
returns no successor bank. `mainnet-execution-only` retains the old boundary.
An explicit `recover-wire` command can recover signature-checked candidate
packets from a historical dump with all signatures; it does not recover
evidence of the original ledger framing.

The signature predicate uses the strict Agave transaction rule (canonical
encoded R, canonical S, no small-order A or R). Firedancer's replay
`fd_executor_txn_verify` selects the same message and static signer keys;
its verifier compares R as a point. The model deliberately requires the
canonical R encoding and does not claim equivalence on noncanonical R.

`svm-test mainnet <dir>` runs blocks that Firedancer dumped while replaying
a mainnet ledger and compares the bank hash, the capitalization and the
lattice hash with what Firedancer computed (which a backtest in turn checks
against the cluster).  `svm-test mainnet-chain <dir>` runs consecutive
blocks on the model's own state: only the first block starts from the dump,
each later one from the bank the model left, and an account is taken from a
dump only if no earlier block had it in view.  Before each block the
model's accounts, capitalization, lattice hash, blockhash queue and fee rate
are compared with the dump's.

Both use `Exec.executeBlock`, proved equal to `Svm.executeBlock` for any
cache, footer included (`BlockTest.runSpec`). The proof of the cached
transaction fold covers both the successor bank and the first inclusion error
(`Exec.blockTxns_eq`, `Svm/Exec/Block.lean`).
The checks between transactions that need the bank in between (lamports
conserved, a durable nonce no longer usable) run on the fixture suites and
in `svm-test mainnet-trace`, which still go step by step
(`BlockTest.runBank`); on mainnet blocks only the conditions the
conservation theorem assumes are checked, from the outcomes.

A dump is `block-<slot>.blockctx` (transactions, the accounts they can
touch, bank fields) and `block-<slot>.footer`, written by the patch in
`tools/fd_oracle/replay_dump.patch`.  The patch also adds accounts the
stock dump lacks: those loaded through address lookup tables (a bug in the
stock dumper), every validator's identity and block revenue collector, and
the accounts the footer reads.

The footer (`Svm/Spec/Alpenglow.lean`) sets the clock and updates the vote
account of every validator that signed one of its certificates.  The model
computes these effects and what they depend on: the ranking of the epoch's
validators (by stake, then BLS key, without those that share a key or an
identity), the signers of each certificate from the ranks set in its
bitmap, the leader's vote account (from the leader schedule), the times
attributed to the certified slots (from the slot durations), the epoch's
reward budget (from the inflation account), the total stake and the
migration epoch.  Each was checked against Firedancer's value on all 562
blocks.  Still taken from the dump:

* each validator's BLS key as of the epoch's stake snapshot and whether it
  is a valid key (the block context does not carry the keys; validity is
  not recomputed);
* the ranks that signed, already decoded from the certificate's bitmap;
* the last restart slot (the dump carries no hard forks; the parent's
  sysvar stands in).

Not checked: the certificates' signatures and the bounds on the producer
time.  A block that failed them would not be on the chain.

A longer run (slots 459691201 to 459711000, 19 718 blocks, each from
Firedancer's dumped pre-state) reproduced the bank hash of 19 711; 6 were
skipped (that build predated ZK ElGamal support) and one differed, slot 459695102. The
cause was in the model: the code of a program was read from the parent
slot's state.  In that block a program's data account was redeployed (its
deploy slot goes from 454907814 to 459695102 between two transactions),
and a later transaction that invokes the program wrote an account in the
model, running the old code, where Firedancer left it untouched.  Program
data is now read from the current state (and refused if deployed in this
slot), which is what the transaction harness always did: the transaction's
own fixture passed before the change.  With the change the block matches,
as do the 562 blocks of the earlier range (also chained on the model's own
state, 562 of 562) and all fixture suites; the
other 19 711 blocks were checked with the earlier build only (their dumps
are not kept).  The block is one of the local regression blocks.

### Speed

`tools/bench/bench.py` replays three mainnet blocks on one thread, checks
their bank hashes and records the times with the git commit in
`bench/results/` (`bench/README.md`). In the paired signed-admission
benchmark (three repetitions), the 446-transaction block took 9.28 s
including 1.37 s in wire admission, versus 7.55 s before the change.
The historical execution-only 562-block run took 5 minutes on 40 threads. The
fast paths live in `Svm/Exec`. In particular, `ProgramCache.lookup_eq`
proves that an image lookup agrees with `readyProgram` under the requested
features. Fingerprints select buckets; hits check the owner and the full
image bytes. `Decoded.correct` ties the decoded words to that program's
text and sBPF version. The bank stores its frozen parent and its writes in
finite maps; `AccountDelta.lookup_applyTo` proves that their merged live
account store has exactly the lookup used during execution.

Against the previous 4096-bucket replay overlay (`3934258`), local
single-thread medians on the two busy benchmark blocks were 9.17 → 9.90 s
(446 transactions) and 12.33 → 12.90 s (1,106 transactions), five runs per
binary. The empty block was 0.26 s with either store (three runs). All bank
hashes and transaction outcomes matched. The finite store removes the
separate overlay and gives whole-bank enumeration; it is not a replay speedup.

Fixtures are replayed in parallel (one task per fixture, results in file
order); `LEAN_NUM_THREADS` sets the number of threads.

Proofs: interpreter metering and fuel adequacy, a metering-free execution
relation with soundness and completeness theorems, program refinement and
equivalence with a simulation principle, symbolic-execution tactics, and a
first optimized-vs-reference refinement (`Svm/Examples/Halve.lean`); no
privilege escalation across invocations (`Svm/Proof/Privilege.lean`).

Replay protection: the bank records each transaction it commits by its
domain-separated BLAKE3 message hash under the blockhash it names, and
`executeTxn` rejects a recorded transaction
with `AlreadyProcessed`.  Transactions with a durable nonce are exempt on
both sides, as in Firedancer: using the nonce advances it.  Entries are
dropped when their blockhash leaves the queue.  Proved
(`Svm/Proof/StatusCache.lean`): a committed transaction without a nonce is
recorded, it stays recorded as others are committed, and a recorded
transaction gets past rejection only if it was admitted with a durable
nonce.  Over blocks (`Svm/Proof/Replay.lean`): a bank *guards* a
transaction if it has it recorded or the blockhash the transaction names
is no longer in the queue.  Committing a transaction without a nonce
guards it for the rest of its block and after (`Guarded.of_block`); the
guard survives every step of block processing and every later block whose
hash is not the one the transaction names (`no_double_execution`); and in
a valid block built on a guarding bank every copy of the transaction ran
on a durable nonce (`no_double_execution_outcomes`).  So a later copy of a
committed transaction runs only if it is admitted on a durable nonce.
Epoch preparation preserves the status cache and recent hash queue
(`SlotBank.prepareBlock_same`). Only successful commits have successor banks:
rejection and cost-limit failure end the block immediately. The replay
theorem assumes no block from the transaction's own on has
the transaction's blockhash as its hash (a hash collision otherwise).
After the recorded Alpenglow genesis slot, `executeBlock` requires a footer
before finalizing the bank. A timestamp-only footer is valid. Footer account
writes preserve the guard (`Guarded.footer` in `Svm/Proof/Replay.lean`).

Conservation (`Svm/Proof/Conservation.lean`, `SlotBank.commit_conserves`):
for every transaction that is included, whatever programs it runs, the
lamports in its accounts after it is committed plus the fee it paid equal
the lamports before; accounts it does not name are untouched
(`commit_account`).  The proof rests on the runtime's own balance check
after execution, not on any property of programs.  Two hypotheses: the fee
fits in 64 bits; and a successful transaction's fee payer is writable after
the demotion of reserved keys and program ids (if it were not, the fee
would be collected without the fee payer's new balance being stored; the
commit loop of Firedancer has the same shape).  Replay asserts both, and
conservation itself, on every transaction.  This is a statement per transaction: over a
block the supply also moves when a sysvar is topped up to rent exemption
and when the footer sets the timestamp account's balance.

What a transaction can change (`Svm/Proof/Access.lean`): committing a
transaction leaves untouched every account it does not list as writable,
other than its fee payer and nonce account (`commit_unwritten`), whatever
its programs do; and a failed transaction changes nothing but those two
(`commit_failed_untouched`).  In particular no transaction changes the
account of a builtin program or a sysvar, unless that key is its fee payer
or nonce account (`commit_reserved`).

Properties of execution (`Svm/Proof/Exec/`): a property of the accounts
and keys that survives every store the account rules allow
(`AccountInv`, `Svm/Proof/Exec/Rules.lean`) survives executing an
instruction (`executeInstr_keeps`), for every program: the builtins, sBPF
code with all 40 syscalls, and nested invocations (by induction on the
free depth of the instruction stack).  A store is allowed (`AllowedStore`)
if it leaves the account's data and owner alone and takes no lamports
from it, or the account's owner is the running
program (the program of the instruction on top of the instruction stack)
and the owner is changed only on zeroed data, or it is the instructions
sysvar. Independently, a store that changes the executable flag must enable
it, leave all other fields alone, and have a writable reference in the
owning program's current frame.

The proofs follow the code.  `derive_inv f` states and proves the lemma
for one function from the lemmas of the functions it calls
(`tools/derive/derive.py` writes them for a file).  Written by hand are
the account operations in `Svm/Spec/Runtime/Borrowed.lean`. Native nonce,
vote and loader writes borrow an existing byte range; enabling a program
checks rent, ownership and writability. The runtime's privileged write of
the current instruction index is restricted to the instructions sysvar. The system
program's code is part of the runtime, so its data changes are also
described exactly (`SystemWrite`), which the nonce proof uses.  The
account operations are given an instruction; that it is the one on top of
the stack (`Running`) is carried as a hypothesis through each program and
discharged where the executor pushes it.  Three uses:

* **Only the owning program changes an account**
  (`runInstructions_steps`): the execution of a transaction is a sequence
  of allowed stores and of changes that leave accounts and keys alone.
* A transaction cannot touch the accounts of a program it does not name
  (`runInstructions_foreign`, and with commit `SlotBank.commit_foreign` in
  `Svm/Proof/Foreign.lean`): executing and committing a transaction leaves
  every funded account of it whose owner is none of its keys with the same
  data, owner and executable flag and no fewer lamports; the fee payer, the nonce account
  and the instructions sysvar are excluded.  "Names" means the owner is in
  the transaction's account list, invoked or not.
* Execution returns as many accounts as it was given
  (`runInstructions_size`), which removed a hypothesis from the
  conservation theorem.

These statements hold for flat, segmented and directly mapped inputs.
`pullAccounts` rechecks the current borrow before synchronizing an account.
Independently, `RegionsValid` relates the live VM write bit for an account
region to that borrow. Both serializer ABIs establish it, VM stores and
growth preserve permission bits, and `pushAccounts` refreshes permissions
against the current owner after CPI. Writable ABI metadata has no account
descriptor and is deliberately outside this property.
For the bank after commit (`SlotBank.commit_changed`): if a funded account
of a transaction comes out with other data, owner or executable flag, or with
fewer lamports, then at some point of the execution its owner was the running
program (fee payer, nonce account and instructions sysvar excluded).

Durable nonces (`Svm/Proof/Nonce.lean`, `Svm/Proof/NonceSuccess.lean`): a
transaction is admitted on a nonce only if the nonce account, one of its
static keys, stores the value the transaction names; so it is not admitted
on that nonce again once the account stores another value or is no nonce
account (`nonce_single_use`).  Every included nonce transaction leaves its
nonce account in that state:

* a failed one, because committing it stores the advanced nonce
  (`nonce_not_reused_after_failure`);
* a successful one, because its first instruction advanced the nonce and
  nothing its later instructions do brings the old value back
  (`nonce_txn_spent`).  The argument
  (`Svm/Proof/Exec/Nonce.lean`): only the owner writes an account, so as
  long as the account is system-owned only the system program does, and
  everything the system program writes into an account is known (the same
  data, zeros into an empty account, or a nonce state: uninitialized, with
  the durable nonce of the newest blockhash, the stored one under another
  authority, or the upgrade of a legacy one); to take the account away
  from the system program its data must be zero.

Together (`nonce_spent`): any included nonce transaction leaves its nonce
spent, and the same transaction, submitted again right after, is rejected
(`nonce_txn_rejected_after`: its blockhash is still not recent and its
nonce is gone).

Hypotheses of the successful case: the native loader is not one of the transaction's accounts and
the system program's account is owned by it (so the system program's key
runs the builtin, not sBPF code); the blockhash queue is not empty;
execution met no modelling gap.  Both cases assume the 32-byte length of a
SHA-256 digest.  Not proved: that the nonce stays spent as later
transactions and blocks run (the rule `nonceKept_inv` that carries the
successful case through a transaction's instructions does not depend on
which transaction runs, so it is the natural start), which also needs that
no later blockhash's durable nonce equals a spent one.  The gap and the
steps to close it are written up at the top of
`Svm/Proof/NonceSuccess.lean`.  No
fixture exercises the status cache (Firedancer's harnesses run without
one); `svm-test mainnet-dup` probes each transaction again against the
bank immediately after its commit and requires every copy to be rejected (1552 copies in two
blocks: 1394 rejected as already processed, 158 by their used nonce).
`executeTxn` takes an already authenticated message. At the `executeWireBlock`
boundary every required signature is verified over the packet's signed slice;
`Wire.VerifiedPackets.at_packet` identifies the executed message at each index.

Proof library: the proofs above are built from a few reusable layers.

* `Svm/Proof/Lib/StateLogic.lean`: a program logic for
  `ExceptT ε (StateM σ)`, with no Solana in it.  `Wp m s Φ` (the result
  and final state of a run satisfy `Φ`) is the core; `Inv P m` (every run
  keeps `P`), `InvAt P s m` (the same from one state, for a write that
  follows a check on that state) and `OkAt Q s m` (what a successful run
  establishes) are its instances, with rules that follow `do` blocks.
  Steps that only read are described by what they return (`Reads`,
  `ReadOnly`).
* `Svm/Proof/Lib/StateTactic.lean`: `inv_auto`, which applies those rules
  and the lemmas labelled `inv`; `derive_inv_for` and `derive_ro`, which
  state and prove such lemmas for a program; `inv_close`, an extension
  point for the goals `inv_auto` leaves.
* `Svm/Proof/Exec/Rules.lean` and `Derive.lean`: the account rules as
  properties of execution (`AllowedStore`, `CtxInv`, `AccountInv`,
  `Running`, `SystemStore`) and `derive_inv`.
* `Svm/Proof/Admission.lean` and `Outcome.lean`: the entry points for a
  proof about one transaction.  `admitTxn_facts` gives what admission
  established (`Admitted.Facts`: keys without duplicates, the bank's
  accounts, writability, the nonce); `executeTxn_included` /
  `executeTxn_admitted` give what `executeTxn` returned for it
  (`Admitted.Included`, with its fields by name); `Included.ending` says
  how it ended (`Admitted.Ending`: no-op, or fee paid and then failed or
  succeeded, with what the instruction loop returned).  `executeTxn_success`
  packages the succeeded case as `Admitted.Successful` for program proofs.
* `Svm/Proof/Commit.lean`: what committing a transaction stores, by
  outcome: the success fold over `commitStep` (`foldl_commitStep_at`),
  `rollback` for a failed one, `commitAccounts` and `commit` per stage, and
  the frame lemmas (`commit_account`, `commit_unwritten`,
  `commit_failed_untouched`).
* `Lib/Post.lean`: `Post Q m` for `Except`, with a loop invariant rule.
  `Lib/Bytes.lean` (all-zero data, copies), `Lib/NonceState.lean` (where
  the fields of a nonce state are, for what `encode` writes and what
  `decode` accepts; the byte reader), `Lib/Array.lean` (indexing, arrays
  without duplicates).

## How much the oracles see

Rules whose only job is to refuse a transaction or a block are listed
separately, with what tests each, in [REJECT_RULES.md](REJECT_RULES.md):
replaying accepted blocks never exercises them.

Passing fixtures only means something where the fixtures reach.  The model
is therefore mutated (`scripts/mutate.sh`: change one line in a scratch
copy, rebuild, rerun) and a surviving mutant is treated as a coverage gap.

The public fixtures, which are checked against both Agave and Firedancer,
turned out to be thin in three places: almost no cross-program invocation
succeeds in them, none runs with `virtual_address_space_adjustments`
(pending on mainnet), and most upgradeable-loader fixtures fail at their
first check.  None runs with exactly the gates active on mainnet either.

`tools/fd_oracle` fills these gaps with fixtures whose expected results
come from Firedancer's own fuzz harness (`libfd_exec_sol_compat.so`):

* `rebaseline.py`: public fixtures with other feature sets;
* `gen_cpi.py`: well-formed invocations of the system program, with
  program derived signers and executable accounts;
* `gen_prog.py`: small generated sBPF programs (real ELFs) that write
  accounts, invoke each other, recurse, and read back;
* `gen_loader.py`: loader instructions set up to succeed, then perturbed;
* `gen_vote.py`: a slot history, a clock and a vote account whose tower was
  built by voting on that history, then any vote program instruction that
  continues it, perturbed at the boundaries the program checks;
* `gen_txn.py`: small system-program transactions at the boundaries of the
  fee, rent, age, nonce and compute budget rules;
* `gen_curve.py`: the curve syscalls at the edges of the point encodings
  (with `GEN_CURVE_KINDS=p256`, the secp256r1 ones);
* `gen_big_mod_exp.py`: modular exponentiation with 220 deterministic
  boundary cases and 1000 random cases (seed 1), including empty operands,
  exponent padding, maximum lengths, invalid moduli, CU exhaustion, memory
  faults, output aliasing and validation order;
* `gen_block.py`: public block fixtures with the per-slot state varied (fee
  rate governor, sysvar balances and contents, missing sysvar accounts, the
  incinerator, the blockhash queue, the accounts of the possible leaders).

Feature arguments: a gate name enables it, `~name` enables it in half of the
fixtures, `=mainnet` first replaces the fixture's set by the gates active on
mainnet (`data/mainnet_features.json`), `=mainnet+` adds the pending ones.

The stored effects come from Firedancer. `scripts/check_generated.py` replays
the original fixture inputs through both the Firedancer and Agave shared
libraries, then checks each distinct set of effects with the Lean harness.
Its per-suite report separates differing bytes, model mismatches, skipped
cases, and validator failures. The generated suites found bugs the public fixtures missed:
account updates were lost when writing a program's output back failed
part-way, and the loader did not reject one account passed in two roles
that it borrows at the same time.

Mutants that still survive, with the reason as argued (not proved):

* CPI: zeroing the tail of a shrunk account's serialized data before the
  callee runs under `virtual_address_space_adjustments`, and the
  memory-from-accounts synchronisation after a *successful* invocation, are
  redundant in the model (the region is truncated, respectively already
  refreshed); the latter still carries the transaction's data-growth total,
  which no fixture exhausts.
* Loader: upgrade resets the program data to a zeroed header and also zeroes
  everything after the new code; each makes the other redundant.  The
  double-borrow errors of deploy and upgrade and an extension needing a
  top-up of exactly one lamport are not reached.
* Vote program, after the generated fixtures (the public ones alone left
  half of 64 mutants alive): the cap of a lockout's exponent at 31 for
  confirmation counts no vote sequence produces, a timestamp check that
  only differs for slot 0, and the refusal of tower votes after the
  Alpenglow migration (the instruction harness never sets it) are not
  exercised.  Four more are equivalent to the model: the bounds on the
  number of slots and lockouts are implied by the 1232-byte limit on
  instruction data, the grace period comparison, and the too-small check
  after the account was grown.
* Blocks, after the generated fixtures (the public ones alone left 29 of 47
  mutants alive; almost all of them have a single staked validator, so the
  leader schedule was invisible until `gen_block.py` varied the stakes):
  the executable flag in an account's hash (no block changes an executable
  account), the signature count of a transaction without effect, the
  rollback of a durable nonce, and eviction from the blockhash queue
  (visible only through a later transaction's age) are not exercised.  Two
  are equivalent to the model: leaving out validators without stake (they
  are never drawn), and the fee split for an odd signature fee (it is
  always a multiple of 5000).
* Cost model: the limits are covered by the direct slot-limit oracle above,
  but are not reached by the block fixtures. The costs of a transaction without
  effect and of secp256k1 signatures are also not reached by any block fixture.
* Crypto syscalls, after `gen_curve.py` (off-subgroup points, coordinates
  of `p` or more, flag bits, scalars at the group order, wrong lengths,
  both byte orders; it killed 6 of 9 mutants the public fixtures left):
  a little-endian BN254 `G1` addition that is too short, and a BLS12-381
  coordinate of `p` or more that is a valid point once reduced, are not
  exercised.  Rejecting the sign flag on an uncompressed BLS12-381 point
  is equivalent to the model (the coordinate is out of range anyway).
* Account rules: the 10 MiB size limit and the per-transaction growth limit
  of `canDataBeResized` are not reached.
* Transactions, after `gen_txn.py` (it killed 14 of 19 mutants in rules the
  public fixtures never reach: blockhash age, durable nonces, the fee
  payer's rent check, the incinerator exemption, transactions without
  effect): the 64 account limit needs an address lookup table to reach
  (64 keys do not fit in a packet) and is not exercised, nor is a durable
  nonce account that is not writable in the first generated set.  The
  unbalanced-transaction check cannot be triggered through the programs
  modelled so far.  Firedancer's `txn_will_fail` shortcut (it loads fewer
  accounts when a transaction is certain to fail) is not modelled; it is
  argued, not shown, to be unobservable.

## Conventions

- Every spec definition names the Firedancer function it models (file and
  function, no line numbers) and the Agave counterpart.
- Version- and feature-gated behaviour is a function of explicit data
  (`SbpfVersion`, `FeatureSet`).  The model defines current mainnet
  behaviour: for gates already active on mainnet that are listed in
  `Svm/Spec/Mainnet.lean` the pre-activation branch is left out, and
  fixtures that disable such a gate are skipped as `baseline`.  Pending
  gates keep both branches.
- Machine words are the fixed-width integers (`UInt64` for a C `ulong`),
  with signed operations through `Int64`; they are bitvectors underneath,
  so `bv_decide` applies.  Sizes, program counters and compute units are
  `Nat`.
- No `sorry`; axioms only in the crypto interface.  No `partial` or `while`
  in `Svm/Spec` (they are opaque to proofs).
- A new semantic lands together with its oracle test, and is mutated before
  it is trusted.
- Long jobs run under a memory cap (`scripts/mutate.sh` uses
  `systemd-run --user --scope -p MemoryMax=8G`): a mutant can remove the
  guard that bounds an allocation.
