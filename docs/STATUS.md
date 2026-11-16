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
| Syscalls: logging, memory ops, hashes, PDA, sysvars, return data, stack height, alloc, CPI, sibling instruction | `syscall` fixtures | 2082 match, 5494 skipped (unmodelled) |
| Program execution: load, verify, serialize, run, deserialize, account rules, CPI | `instr/vm-programs` | 2965 match, 436 skipped (unmodelled) |
| System program (incl. durable nonces) | `instr/system` | 7400 / 7400 |
| Upgradeable loader: buffers, deploy, upgrade, authorities, close, extend | `instr/bpf-loader-v3` | 2849 match, 1 skipped (unmodelled) |
| Compute budget program, loader dispatch | `instr/{compute-budget,bpf-loader,bpf-loader-v2,bpf-loader-v4,unknown}` | 2690 / 2690 |
| Transactions: compute budget, fees, lookup tables, age and durable nonces, fee payer, loading limits, execution, rent-state and balance checks, rollback accounts | `txn` fixtures | 7115 match, 621 skipped (unmodelled) |
| Signature precompiles (ed25519, secp256k1, secp256r1), curve arithmetic in pure Lean | `instr/precompile` | 19 292 / 19 292 |
| CPI and program execution in the three account-mapping modes; loader instructions that get past their first check | generated, Firedancer as oracle (`scripts/gen_oracles.sh`), 35 948 fixtures | 35 076 match, 872 skipped (unmodelled syscalls) |
| All of the above with the mainnet feature set | public and generated fixtures re-run through Firedancer, 36 917 fixtures | 30 986 match, 5931 skipped (unmodelled syscalls) |

Skipped fixtures reach a part of the runtime the model does not define
yet; the executor reports this explicitly (`InstrOutcome.unmodelled`) and
never approximates.  Not modelled yet: cryptographic syscalls (curve25519,
bn254, bls12-381, secp256k1, poseidon, big_mod_exp), the vote and zk
programs, committing transactions (fee distribution, accounts hash) and
blocks.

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
* `gen_loader.py`: loader instructions set up to succeed, then perturbed.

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
* Account rules: the 10 MiB size limit and the per-transaction growth limit
  of `canDataBeResized` are not reached.
* Transactions (public `txn` fixtures only; no generator yet): the 64
  account limit, "nonce already advanced", the exact blockhash age limit,
  fee payers with data of a size other than 0 or 80, the fee payer's rent
  check, the zero loaded size of the instructions sysvar and its writable
  flag bit, the incinerator exemption, the unbalanced-transaction check, the
  lookup table size limit, and the vote program's compute allowance are not
  exercised.  Firedancer's `txn_will_fail` shortcut (it loads fewer accounts
  when a transaction is certain to fail) is not modelled; it is argued, not
  shown, to be unobservable.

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
