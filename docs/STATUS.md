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
| Syscalls: logging, memory ops, hashes, PDA, sysvars, return data, stack height, alloc, CPI, sibling instruction; secp256k1 recover, curve25519 and ristretto group operations, BN254 (add, multiply, pairing check, compression), Poseidon, BLS12-381 (group operations, decompression, pairing) | `syscall` fixtures | 7576 / 7576 |
| Program execution: load, verify, serialize, run, deserialize, account rules, CPI | `instr/vm-programs` | 3401 / 3401 |
| System program (incl. durable nonces) | `instr/system` | 7400 / 7400 |
| Upgradeable loader: buffers, deploy, upgrade, authorities, close, extend | `instr/bpf-loader-v3` | 2850 / 2850 |
| Vote program: tower votes in all encodings, authorization (with BLS proof of possession), commission, collectors, withdraw | `instr/vote` | 8486 / 8486 |
| Compute budget program, loader dispatch | `instr/{compute-budget,bpf-loader,bpf-loader-v2,bpf-loader-v4,unknown}` | 2690 / 2690 |
| Transactions: compute budget, fees, lookup tables, age and durable nonces, fee payer, loading limits, execution, rent-state and balance checks, rollback accounts | `txn` fixtures | 7640 match, 96 skipped (unmodelled) |
| Signature precompiles (ed25519, secp256k1, secp256r1), curve arithmetic in pure Lean | `instr/precompile` | 19 292 / 19 292 |
| CPI and program execution in the three account-mapping modes; loader instructions that get past their first check | generated, Firedancer as oracle (`scripts/gen_oracles.sh`), 35 948 fixtures | 35 948 / 35 948 |
| Blocks within an epoch: slot sysvars, transaction commit, cost limits, leader schedule, fee payout, accounts lattice hash, bank hash | `block` fixtures | 539 match, 72 skipped (68 unmodelled, 4 baseline) |
| Slot-time reductions and cost admission: delayed activation, warmup epochs, all gate combinations, custom genesis durations, 100M scaling and exact limit boundaries | Firedancer's slot-parameter lookup and cost tracker (`scripts/test_slot_limits.sh`) | 26 880 / 26 880 |
| Vote program past its first checks: towers built from a slot history, every instruction, three feature sets | generated, Firedancer as oracle (`gen_vote.py`), 27 000 fixtures | 26 628 match, 372 skipped (V5 vote state) |
| Per-slot bookkeeping in other states: fee rate, sysvar balances and contents, missing sysvars, leader accounts | generated, Firedancer as oracle (`gen_block.py`), 6300 fixtures | 5679 match, 621 skipped (596 unmodelled, 25 baseline) |
| Two slots in a row: the model's state after a public block is the input of a second block that Firedancer executes | generated (`gen_chain.py`), 535 fixtures | 534 match, 1 skipped (unmodelled) |
| Curve syscalls at the edges of the point encodings (BN254, BLS12-381, curve25519) | generated (`gen_curve.py`), 3000 fixtures | 3000 / 3000 |
| Modular exponentiation syscall: arithmetic, padded encodings, CU boundaries, memory faults and output aliasing | generated (`gen_big_mod_exp.py`), Firedancer as oracle | 1220 / 1220, none skipped |
| Transaction rules at their boundaries: fee payer, blockhash age, durable nonces and their rollback, compute budget | generated (`gen_txn.py`), 6000 fixtures | 6000 / 6000 |
| Mainnet transactions: every transaction of slots 459 690 635 to 459 691 200 (567 slots after a snapshot), dumped by Firedancer during a backtest whose bank hashes all matched | Firedancer `[capture] dump_txn_as_fixture` on a mainnet ledger, 360 108 fixtures | 360 108 / 360 108, none skipped |
| All of the above (except vote and blocks) with the mainnet feature set | public and generated fixtures re-run through Firedancer, 36 917 fixtures | 36 917 / 36 917 |

Skipped fixtures reach a part of the runtime the model does not define
yet; the executor reports this explicitly (`InstrOutcome.unmodelled`) and
never approximates.  Not modelled yet: the secp256r1 curve syscalls, the zk
ElGamal proof program, the V5 vote state (SIMD-0674), and everything that happens
when a slot starts a new epoch (feature activation, stake activation,
rewards and their partitioned distribution).

The elliptic curve arithmetic is written out in Lean (`Svm/Spec/Crypto`):
Ed25519 and Ristretto, secp256k1 and secp256r1, BN254 and BLS12-381 with
their pairings, Poseidon, and hashing to the BLS12-381 `G2` group.  It
favours clarity over speed (affine coordinates, natural numbers).  The
BLS12-381 pairing is `blst`'s, which is the cube of the textbook reduced
pairing; hash-to-curve was checked against `blst` directly.

The block model takes the stakes the leader schedule is drawn from as an
input.  Address lookup tables and the program data of invoked programs are
read from the state the parent slot left, so a deployment or a table
extension takes effect in the next slot; the block fixtures do not
exercise this (their harness makes the bank its own parent).
`executeBlocks` chains blocks within an epoch.  It is checked in two ways
with `gen_chain.py`: the model's state after a block is given to Firedancer
as the pre-state of a following block, and `svm-test chain` runs both
blocks through `executeBlocks` and compares the second bank hash with
Firedancer's (534 pairs match, 1 skipped).

Slot cost limits use the effective 400/350/300/250/200 ms parameters.
Reduction gates take effect at the next epoch boundary; `FeatureSet.activationSlot`
supplies their activation history (fixture feature lists activate at zero).
The 100M feature scales block and writable-account compute limits only.
`scripts/test_slot_limits.sh <firedancer>` compiles the reference C functions,
compares their parameters and cost-admission decisions, and checks that
`SlotBank.commit` enforces the selected block limit. It also runs in `scripts/test.sh`.
The oracle detects mutations that remove the epoch delay, make commit use
the default limits, or incorrectly apply 100M scaling to the data-size limit.

Fixtures are replayed in parallel (one task per fixture, results in file
order); `LEAN_NUM_THREADS` sets the number of threads.

Proofs: interpreter metering and fuel adequacy, a metering-free execution
relation with soundness and completeness theorems, program refinement and
equivalence with a simulation principle, symbolic-execution tactics, and a
first optimized-vs-reference refinement (`Svm/Examples/Halve.lean`); no
privilege escalation across invocations (`Svm/Proof/Privilege.lean`).

## How much the oracles see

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
* `gen_curve.py`: the curve syscalls at the edges of the point encodings;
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

These are Firedancer-only oracles; being ordinary fixtures they can be run
through Agave as well.  They found model bugs the public fixtures missed:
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
- Machine words are `BitVec`; sizes, program counters and compute units are
  `Nat`.
- No `sorry`; axioms only in the crypto interface.  No `partial` or `while`
  in `Svm/Spec` (they are opaque to proofs).
- A new semantic lands together with its oracle test, and is mutated before
  it is trusted.
- Long jobs run under a memory cap (`scripts/mutate.sh` uses
  `systemd-run --user --scope -p MemoryMax=8G`): a mutant can remove the
  guard that bounds an allocation.
