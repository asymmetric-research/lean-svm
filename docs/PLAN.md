# Solana runtime in Lean 4 ("svm-lean") - project plan

## Context

Goal: an executable Lean 4 formalization of the Solana runtime (SVM) that
captures its consensus-relevant semantics, so that (a) properties of on-chain
programs can be proved against it, (b) two sBPF binaries can be proved
equivalent (optimized vs. reference), and (c) dev tooling (effect analysis, CU
bounds, symbolic execution) falls out of the same model.

Decisions taken with the user:

- **Standalone repo** (working name `~/Documents/svm-lean`), own Lake project.
  Firedancer/Agave are only test oracles.
- **Firedancer is the primary source** the model is written against (clean
  APIs, interpreter only, no JIT). Agave is the second differential oracle.
  A three-way disagreement is a finding, not something to paper over.
- **Top boundary: a sequence of blocks (slots), each a list of
  transactions**, against an account store. Slot structure is first-class
  because some transaction-visible semantics depend on it: a program
  deployed/upgraded in slot N is only executable from slot N+1 (delayed
  visibility, cf. FD `test_programdata_delayvis.c`), and the lifecycle of an
  account that is closed and re-funded differs within a slot vs. across
  slots. Epoch-boundary processing (rewards, stake bookkeeping) stays out of
  scope for now, behind an interface that admits it later.
- **First proof target: optimized-vs-reference program equivalence.**

Toolchain: elan is installed (`~/.elan/toolchains` has v4.31.0, v4.34.1);
`lean` is not on the bash PATH. Pin one release in `lean-toolchain`.

## Scope and boundaries

In scope (consensus-relevant, must match bit-for-bit):

- sBPF v0-v3 decoding, static verification, interpretation
  (`src/flamenco/vm/fd_vm_interp_core.c`, `fd_vm.c`, `src/ballet/sbpf/`).
- Compute-unit metering, including the exact point of exhaustion.
- Memory map: regions, access checks, stack frames/gaps, direct mapping.
- Syscalls (`src/flamenco/vm/syscall/`, 40-ish registered in `fd_vm_syscall.c`).
- Account model, borrow rules, instruction context, privilege checks
  (`fd_borrowed_account.c`, `fd_executor.c`).
- Input serialization/deserialization (`fd_bpf_loader_serialization.c`).
- CPI (`fd_vm_syscall_cpi_common.c`), return data, stack height.
- ELF loading (`src/ballet/sbpf/fd_sbpf_loader.c`).
- Native programs: system, compute budget, BPF loaders, ALUT, precompiles,
  later vote/stake/config/zk-elgamal.
- Transaction loading, fee collection, rent checks, commit, account lthash.
- Feature gates: every semantic is a function of an explicit `FeatureSet`.

- Slot structure: program-cache visibility across slots, slot-scoped
  account lifecycle, sysvars derived from slot progression.

Out of scope: networking, consensus, PoH, shreds, accounts-db storage,
snapshots, banking/scheduling, RPC, JIT. Deferred (supplied by the oracle
trace as `BoundaryInput`): vote-derived clock timestamp, fee/rent
distribution, epoch-boundary processing (rewards, stake bookkeeping,
feature activation).

**Observable-equivalence contract** (the definition of "the same"), written
down as `Svm/Conformance/Observable.lean` and used by every test:

| Must match exactly | Matched by class only | Ignored |
|---|---|---|
| success/failure, post-state of every writable account, CU consumed, return data, fee charged, account lthash | error kind (instruction error vs. txn error vs. VM fault); exact custom error code where it reaches account state or return data | log text, VM-internal error enum, trace output, timings |

Error codes that programs can observe via CPI return or that land in a
committed status are kept exact; the rest are coarsened deliberately and the
coarsening function is one explicit Lean definition.

## Architecture

Four layers, each a separate Lake library so proofs never depend on IO code:

```
Svm.Spec      pure semantics, no IO, no FFI      <- what theorems are about
Svm.Exec      efficient executable refinement     <- what replay runs
Svm.Proof     program logic, tactics, automation  <- what users import
Svm.Harness   protobuf, FFI, CLI, replay driver   <- testing only
```

Module layout:

```
Svm/Spec/
  Basic.lean          Pubkey, Lamports, Slot, U64 = BitVec 64, ByteArray lemmas
  Features.lean       FeatureSet (generated from FD feature_map.json)
  Sbpf/Instr.lean     inductive Instr (decoded, version-indexed)
  Sbpf/Decode.lean    bytes -> Instr, with encode/decode round-trip theorem
  Sbpf/Verify.lean    static verifier
  Sbpf/Memory.lean    regions, translate, load/store
  Sbpf/Step.lean      small-step: step : Program -> VmState -> Outcome
  Sbpf/Cost.lean      CU constants and charging
  Syscall/*.lean      one file per family (Log, Mem, Hash, Pda, Sysvar, Curve, Cpi, ...)
  Account.lean        Account, AccountMeta, BorrowedAccount invariants
  Instr/Context.lean  InstrCtx, TxnCtx, call stack
  Instr/Serialize.lean  aligned/unaligned/direct-mapped ABI
  Loader/Elf.lean     ELF parse + relocation
  Program/*.lean      System, ComputeBudget, BpfLoader, Alut, Precompile, ...
  Txn/Load.lean  Txn/Fee.lean  Txn/Execute.lean  Txn/Commit.lean
  ProgramCache.lean   entries with deploy/effective slot
  Block.lean          ChainState, executeBlock, executeBlocks, applyBoundary
  Crypto/Iface.lean   opaque crypto primitives + their algebraic axioms
  Hash/LtHash.lean
Svm/Exec/             array-backed memory, fuel-free loop, @[extern] crypto
Svm/Proof/            see "Proof layer"
Svm/Conformance/      Observable.lean, fixture decoders
Svm/Harness/          sol_compat exports, replay CLI
```

### Key design choices

1. **One semantics, parameterized, not two.** `Spec` is executable. `Exec`
   exists only where the spec's data structures are too slow (memory as
   `ByteArray` with region table instead of a function; program as decoded
   `Array Instr`). Each `Exec` definition carries a refinement theorem
   (`Exec.f = Spec.f` or a simulation), wired with `@[implemented_by]`/`csimp`
   so users reason about `Spec` and run `Exec`. No definition is duplicated
   without such a theorem.

2. **Small-step core with an explicit effect interface.** The interpreter is
   `step : VmState -> StepResult` where
   `StepResult = next s | syscall id s | exit r | fault e`. Syscalls and CPI
   are handled by an outer handler over an `InvokeCtx`. This keeps the sBPF
   layer provable in isolation and lets CPI be a recursive call of the
   instruction executor bounded by stack height (structural termination via
   the max depth, CU as the fuel for the interpreter loop - no artificial
   fuel parameter).

3. **Machine words are `BitVec`.** Registers `BitVec 64`, so `bv_decide`,
   `bv_omega`, and `simp` bitvector normal forms work out of the box. Core
   `Spec` depends on Lean core + Std only; Mathlib is allowed in `Proof`
   and in crypto-algebra files, never in `Spec/Sbpf`.

4. **Crypto is an interface, not an implementation.** `Crypto/Iface.lean`
   declares sha256, keccak, blake3, ed25519/ristretto, secp256k1, bn254,
   poseidon, big_mod_exp as opaque functions with the laws proofs need
   (determinism, lengths, group laws where relevant). `Exec` binds them via
   `@[extern]` to a small C shim (reuse Firedancer `src/ballet` builds).
   Pure Lean reference implementations can be added per primitive later
   without touching users. PDA derivation is specified over the opaque sha256.

5. **Features and sBPF version are data.** Every rule takes `FeatureSet` and
   `SbpfVersion` explicitly; mirror the predicates in
   `src/ballet/sbpf/fd_sbpf_loader.h:380-418`. Generate `Features.lean` from
   `src/flamenco/features/feature_map.json` with a script so it cannot drift.

6. **Multi-block top level, with a narrow slot-boundary hook.**
   ```
   structure SlotEnv where   -- what a txn can read that it does not own
     slot        : Slot
     features    : FeatureSet
     blockhashes : BlockhashQueue
     epochStakes : ...
   structure ChainState where
     store    : AccountStore      -- typeclass-abstracted finite map
     programs : ProgramCache      -- entries carry deploy slot / effective slot
     env      : SlotEnv
   structure Block where
     slot     : Slot
     txns     : List Txn
     boundary : BoundaryInput     -- see below
   def executeTxn    : SlotEnv -> ProgramCache -> AccountStore -> Txn -> ...
   def executeBlock  : ChainState -> Block -> ChainState × BlockResult
   def executeBlocks : ChainState -> List Block -> ChainState × List BlockResult
   ```
   Three kinds of state are kept distinct because they have different
   lifetimes: *transaction-scoped* (borrows, CU meter, return data),
   *slot-scoped* (program cache visibility, accounts touched this slot,
   zero-lamport accounts pending cleanup) and *chain-scoped* (the store).
   The slot-scoped rules are modeled, not imported:
   - program cache: deploy/upgrade/close in slot N marks the entry
     unusable for the rest of N and effective at N+1;
   - account lifecycle: what a later txn in the same slot sees for an
     account drained to zero lamports earlier in that slot, vs. what a
     later slot sees after end-of-slot cleanup. The exact rule is taken
     from the FD/Agave source and pinned by dedicated multi-txn and
     multi-slot tests before anything is built on it;
   - sysvars derived deterministically from slot progression (Clock.slot,
     SlotHashes, RecentBlockhashes/blockhash queue registration, fee rate).
   `BoundaryInput` carries what is *not* modeled yet: Clock timestamp
   (vote-derived), fee/rent distribution, epoch-boundary deltas (rewards,
   stake/vote bookkeeping, feature activations). `executeBlock` applies it
   through one function, `applyBoundary`. A later `Svm.Bank` layer replaces
   oracle-supplied `BoundaryInput` with a computed one field by field;
   nothing below `Block.lean` changes.

7. **Traceability to source.** Each spec definition carries a doc comment
   naming the FD function it models (file + function, no line numbers) and
   the Agave counterpart. A script checks the named FD symbols still exist,
   and a CI job diffs the pinned FD commit against HEAD for the covered files
   to flag semantics that moved.

## Proof layer (`Svm/Proof`)

Built in the order the first proof target needs it:

- **Symbolic execution**: `sbpf_step` / `sbpf_run n` tactics that unfold the
  decoded instruction at a concrete pc, with a simp set (`@[sbpf_simp]`)
  normalizing register and memory updates. Memory lemmas: read-over-write for
  disjoint/equal ranges, region frame rule.
- **Program logic**: Hoare triples over `VmState` with CU as a resource
  (`{P} prog[pc..pc'] {Q} using <= c CU`), a frame rule for untouched
  accounts/memory, loop-invariant rule. Start shallow (definitions + lemmas);
  only move to a separation-logic library if the frame reasoning demands it.
- **Equivalence**: `ObsEquiv p q` defined over the observable contract, in two
  strengths - *exact* (same CU) and *refinement* (`q` uses <= CU of `p`,
  same effects whenever `p` succeeds within budget). Relational simulation
  rule with cut points, so proofs are per basic-block pair. Note the
  semantic subtlety up front: an optimized program is rarely equivalent on
  inputs where the original runs out of CU, so refinement is the useful
  default theorem.
- **Effect summaries**: `writes`, `reads`, `cpiTargets`, `maxCu` as derived
  predicates; these are what the tooling exposes.
- **Decision procedures**: a certified block-level equivalence checker
  (bit-blast straight-line blocks via `bv_decide`) so peephole-style
  optimizations are discharged automatically.

Tooling that falls out (later milestones, not committed scope): CU upper
bound prover, "which accounts can this instruction modify" analyzer,
translation validation for sBPF optimizers, counterexample-producing
symbolic executor, verified decompiler front end.

## Testing strategy

Cheapest and most local first; every layer has an oracle before the next
layer is started.

1. **Instruction vectors.** Parse Firedancer's
   `src/flamenco/vm/instr_test/{v0,v2,v3}/*.instr` (text format: opcode,
   regs, imm -> ok/vfy/fault + result regs) directly as Lean tests.
2. **solfuzz fixtures.** Decode protosol fixtures (`VmContext`,
   `SyscallContext`, `InstrContext`, `TxnContext`, `ELFLoaderCtx`; schema in
   `src/flamenco/runtime/tests/generated/*.pb.h`, vectors from
   `firedancer-io/test-vectors` at the SHA in
   `contrib/test/test-vectors-commit-sha.txt`) and compare under
   `Observable`. Needs a minimal protobuf decoder in Lean (wire format only,
   hand-written message structs for the ~10 messages used).
3. **Lean as a solfuzz target.** Export the `sol_compat_*_v1` ABI
   (`src/flamenco/runtime/tests/fd_sol_compat.h`: `vm_interp`,
   `vm_syscall_execute`, `instr_execute`, `txn_execute`, `elf_loader`,
   `vm_serialize_execute`) from Lean via `@[export]` into a shared library.
   Then the existing solana-conformance / solfuzz tooling fuzzes
   Lean vs. Firedancer vs. Agave with no new infrastructure.
4. **Mainnet multi-block replay.** A dumper (extend the existing
   `fd_dump_pb.c` path, which already emits `TxnContext`/`BlockContext`
   protobufs during backtest) records, for a contiguous slot range: the
   initial state of every account touched, each block's transactions, each
   block's `BoundaryInput`, per-txn results and the per-slot lthash. The Lean
   driver runs `executeBlocks` from the initial state only - later blocks
   consume Lean's own post-state, so cross-txn and cross-slot effects are
   really exercised. Compared: every txn result, and per slot the cumulative
   account lthash (`fd_hashes_account_lthash_simple` semantics,
   `src/flamenco/runtime/fd_hashes.h`). Per-txn comparison localizes
   failures; lthash is the summary check. Ranges crossing an epoch boundary
   work as soon as the dumper captures the boundary deltas.
   Also here: `block_execute` solfuzz fixtures and hand-written multi-slot
   scenarios (deploy-then-invoke same slot vs. next slot; close-then-refund
   same slot vs. next slot; upgrade mid-slot).
5. **Property tests inside Lean** (Plausible): decode/encode round trip,
   serialize/deserialize round trip, Exec-vs-Spec agreement for anything not
   yet proved.

Coverage tracking: a generated table of syscalls / native-program
instructions / feature gates with status `modeled | fixture-tested |
fuzzed | replayed`, so "what is trusted" is always explicit.

## Equivalence to the C / Rust implementations

Tiered, honest about what is proof and what is testing:

- **Tier 0 - differential (all components).** Items 2-4 above. This is the
  baseline everywhere and the only tier for most of the runtime.
- **Tier 1 - table equivalence.** For data-like semantics (opcode validity
  per version, CU cost constants, syscall registration per feature, error
  mapping) extract the tables from FD headers with a script and check them
  against the Lean definitions by `decide`/generated tests.
- **Tier 2 - exhaustive/bounded checking of small pure functions.** ALU
  instruction semantics are functions of (opcode, dst, src, imm): compile
  the FD handler and check against Lean exhaustively on structured inputs
  plus SMT equivalence on the bitvector expression (FD C -> LLVM IR -> SMT
  via an existing translator, against the Lean `BitVec` term exported to
  SMT-LIB).
- **Tier 3 - mechanized, selected components.** Rust side: translate
  pure, self-contained Agave/solana-sbpf functions to Lean with
  Aeneas/Charon and prove them equal to `Spec` (interpreter step, cost
  computations, serialization are plausible candidates; anything using
  unsafe or the JIT is not). C side: there is no mature C-to-Lean
  pipeline; do a time-boxed spike on the FD interpreter core before
  committing. Treat Tier 3 as research with an explicit go/no-go, not as a
  deliverable the roadmap depends on.

## Milestones

Each ends with a green oracle and a short written note of known gaps.

- **M0 Skeleton.** Repo, Lake libs, CI (build + tests + `sorry`/axiom
  audit listing every axiom used), toolchain pin, `Observable.lean`,
  traceability-comment convention, coverage table generator.
- **M1 sBPF core.** `Instr`, decode, verifier, memory, step, CU for
  v0-v3. Oracle: `.instr` vectors, then `vm_interp` fixtures.
- **M2 Proof kit v0 + first equivalence.** Symbolic execution tactics,
  memory lemmas, `ObsEquiv`, block-level `bv_decide` checker. Deliverable:
  two hand-written sBPF variants of a small pure routine proved equivalent,
  with CU refinement. Done before syscalls on purpose - it validates that
  the representation is pleasant to prove over while it is still cheap to
  change.
- **M3 Syscalls, non-CPI.** One family per PR: abort/panic, log, mem*,
  alloc, hash, PDA, sysvar getters, return data, stack height, curve/bn254/
  poseidon/big_mod_exp through `Crypto.Iface`. Oracle: syscall fixtures.
- **M4 Account model + instruction execution.** Accounts, borrow rules,
  `InstrCtx`, serialization, ELF loader, BPF loader `invoke` path.
  Oracle: `instr_execute`, `elf_loader`, `vm_serialize` fixtures.
- **M5 CPI.** Both ABIs, account sync, privilege escalation checks,
  realloc limits. Oracle: CPI syscall fixtures + FD `test_cpi_semantics`
  cases ported.
- **M6 Native programs.** System, compute budget, ALUT, loader management
  instructions, precompiles; then vote/stake/config/zk as needed by replay.
- **M7 Transactions.** Loading, fees, rent, nonces, commit, lthash,
  `executeTxn`. Oracle: `txn_execute` fixtures; export as solfuzz target
  (three-way fuzzing begins).
- **M8 Blocks.** `ChainState`, program cache with delayed visibility,
  slot-scoped account lifecycle, slot-derived sysvars, `applyBoundary`,
  `executeBlocks`. Oracle: `block_execute` fixtures + the hand-written
  multi-slot scenarios.
- **M9 Mainnet multi-block replay.** Dumper + replay driver + per-slot
  lthash compare on real slot ranges; performance work in `Exec` driven by
  measured hot spots.
- **M10 Real program proof.** Equivalence of a real optimized program
  against its reference (candidate: one instruction of p-token vs.
  SPL Token), extending the proof kit with account-level frame reasoning.
- **Later.** `Svm.Bank` (computing `BoundaryInput`: epoch rewards, stake
  bookkeeping, vote-derived clock), Tier 3 equivalence,
  tooling products.

## Maintainability rules

- No `sorry` on `main`; axioms only in `Crypto/Iface.lean` and listed by CI.
- `Spec` files stay small and literal; cleverness lives in `Exec` or `Proof`.
- Every new semantic lands with its oracle test in the same PR.
- The model defines current mainnet behaviour (decision of 2026-11-14,
  replacing the earlier "never delete gated behaviour" rule). For a gate
  already active on mainnet, the pre-activation branch is not modelled;
  such gates are listed in `Svm/Spec/Mainnet.lean` with their activation
  slot, and fixtures that disable one are skipped as `baseline`, counted
  separately from `unmodelled`. Pending and not-yet-requested gates keep
  both branches. Consequence: slots before an assumed gate's activation are
  out of scope for replay.
- Simp sets are curated and named; no global `@[simp]` on unfolding lemmas
  for big definitions (keeps proof performance predictable).
- Pin FD and Agave commits in the repo; bump deliberately with the
  moved-semantics diff from "Traceability".

## Risks

- **Proof ergonomics vs. executable speed** pull the representation in
  opposite directions. Mitigation: M2 before the model grows; Spec/Exec
  split with refinement theorems.
- **Scope creep via native programs** (vote/stake are large). Mitigation:
  replay first on batches filtered to modeled programs; coverage table makes
  the gap visible.
- **Lean compile times / kernel reduction** on big interpreters. Mitigation:
  decoded `Instr` inductive, `bv_decide` for blocks, avoid `decide` on big
  terms, benchmarks in CI.
- **FD-specific behavior leaking in as "spec".** Mitigation: Agave oracle
  from M1 on via shared fixtures, three-way fuzzing from M7.
- **Direct mapping / memory aliasing** is the subtlest part of the memory
  model. Design the region table for it in M1 even though it is exercised in
  M4/M5.

## Verification of the plan's first step (M0 + M1)

1. `lake build` clean on the pinned toolchain; CI axiom audit prints only
   the expected list (empty until M3).
2. `lake exe svm-test instr <fd>/src/flamenco/vm/instr_test` passes all
   v0/v2/v3 vectors.
3. `lake exe svm-test fixtures vm_interp <test-vectors>/vm_interp/fixtures`
   passes under `Observable`; failures are triaged as model bug vs.
   FD/Agave divergence and recorded.
4. Round-trip theorem `decode (encode i) = some i` proved, and a Plausible
   test for `Exec.step = Spec.step` green.
