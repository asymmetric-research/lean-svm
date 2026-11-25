# Where signed replay spends its time on `9i`

Baseline: `75a30888ef699f5cfcc331279cfa62d5188dea4f`, after the Ed25519 refinement. **For continuous replay, select the program cache from the prepared bank first**: two post-rollover slots were 3.5× and 5.7× faster. **For the rollover itself, materialize the vote indexes**: it saved 89–91 seconds in two orders. On the three default fresh-process blocks, constructing and decoding each program once saved 10.5% in the interleaved comparison. These are separate measured effects, not additive projections.

**Production follow-up (`bff3c3b` versus `fc3b873`):** one same-core pair using `mainnet-chain`, including input reads, took **249.11 → 90.60 s** across slots `461375999`–`461376002` (**2.75×**). The four slot times were 9.34 → 10.79, 167.10 → 64.52, 18.16 → 4.71, and 53.42 → 9.47 s. On Liam's devbox the production binary replayed all 42 consecutive signed captures through `461376040` in **215.16 s**, with zero bank-hash, capitalization or lattice-hash mismatches.

## Continuous replay: select the program cache after bank preparation

At epoch 1067 → 1068 the cache created from the dump and the prepared bank agreed on **every feature's enabled flag**, but differed on **92 activation slots**. `ProgramCache.lookup` correctly treats those environments as different and falls back to `prepareImage` on every lookup. Even invocations of the same program within one block then pay again for loading the ELF, verifying it and decoding its text.

The experiment builds the slot's candidate entries with the **executing bank's features after `prepareBlock`**. The actual account used for lookup must still match the entry's complete source bytes and owner. No image is carried between slots in this comparison. In the repeat, the executable selection is in `Svm/Exec/Block.lean`; `blockAfterPrepare_eq` and `verifiedAfterPrepare_eq` relate it to the original block and authenticated-packet entry points.

| Slot | Stock cache → prepared-bank cache, seconds | Speedup | Reverse-order repeat under `perf`, seconds |
|---|---:|---:|---:|
| 461376000, rollover | 144.22 → 144.29 | 1.00× | 137.50 prepared-bank only |
| 461376001 | 14.35 → 4.13 | 3.48× | 14.16 → 3.59 |
| 461376002 | 42.60 → 7.54 | 5.65× | 41.16 → 7.34 |

These are complete `chainStep` wall times, excluding reading the three input files. Each run started at `461375999`, continued on the model's own bank, and checked the signed packets, bank hashes, capitalization, and final accounts lattice hashes. Both alternatives at a slot received the same immutable parent. Loading/verifying/decoding was visible in **74% and 77%** of stock user-cycle samples at `001` and `002`, versus **33% and 22%** with the prepared-bank cache. This four-block experiment is not the acceptance test through the final reward partition.

## Epoch rollover: build each vote index once per reward calculation

The rollover block had just 58 transactions. With the program cache already aligned, 19,110 cycle samples on this block put **64.1%** of cycles in `Epoch.indexedVotes` and **29.8%** in BLS G1 multiplication. These are inclusive stack shares. In `Svm/Spec/EpochRewards.lean`, `indexedVotes` appears to return a reusable lookup function. In the emitted C it accepts both the validator array and the key, constructs the index, then looks up the key. Each call inside the delegation loop repeats the construction.

`reward-index.patch` materializes three `Weights` values before entering the loop (current, older and oldest validators), and passes them to point lookups inside the loop. The C emitted for the probe has exactly those three build sites outside the loop. `Exec.RewardIndex.calculateIndexed_eq` is definitional equality for **all** inputs; the calculation keeps the existing vote keys, commissions, reward arithmetic, payout order and snapshot choices. `prepareBlockIndexed_eq` links the specialized callers back to bank preparation.

| Rollover test, same binary and prepared-bank cache | Original | Materialized indexes | Speedup | Seconds saved |
|---|---:|---:|---:|---:|
| Original first | 139.50 s | 48.32 s | **2.89×** | 91.19 s |
| Materialized first | 137.04 s | 48.10 s | **2.85×** | 88.93 s |

Both orders started from `461375999` and compared the **same carried parent** at `461376000`; the indexed branch then continued to `461376002`. All ten evaluated chain steps across the two runs matched the bank hash, capitalization and lattice hash. This is a measured rollover saving, not a recurring cost on every block.

## Fresh-process replay: build each program and decode its text once

Seven uninstrumented repetitions per block; medians in seconds. Min–max describes the observed total, not a confidence interval. The harness's `prepare` phase is bank preparation: lazy program preparation is charged to `execute`.

| Slot | Txns | Total [min–max] | Parse | Verify | Prepare | Execute | Commit | Footer | Finalize |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 459690635 | 446 | 5.009 [4.962–5.245] | .109 | .205 | .001 | 3.513 | .961 | .204 | .017 |
| 459690636 | 0 | .151 [.150–.151] | .007 | .000 | .001 | .000 | .000 | .138 | .005 |
| 459691084 | 1,106 | 6.113 [6.089–6.274] | .123 | .511 | .001 | 4.533 | .719 | .205 | .017 |

Sum of median block times: **11.273 s**. Execution took 70% and 74% of the nonempty blocks. The top ten transactions accounted for 32% and 19% of measured transaction time, respectively (using the runner's per-transaction fastest observations). All 21 bank hashes matched.

| Whole-process measurement | 635 | 636 | 1084 |
|---|---:|---:|---:|
| User instructions, billions | 81.77 | 3.66 | 95.20 |
| User cycles, billions | 24.29 | .94 | 29.64 |
| Instructions/cycle | 3.37 | 3.88 | 3.21 |
| Branch misses / branches | .27% | .18% | .30% |
| Cache misses / 1,000 instructions | 1.09 | .04 | 1.27 |
| Image loading, verification or decoded table, % sampled cycles | 29.5 | 0 | 24.3 |
| VM step on stack, % | 19.7 | 0 | 24.3 |
| Accounts lattice hash or BLAKE3 on stack, % | 20.5 | 54.2 | 11.4 |
| Allocator/refcount leaf, % | 25.1 | 14.5 | 27.2 |

Three separate `perf stat` runs per block, 100% event running time, zero migrations, nine matching bank hashes. The PMU covers process startup, input and output as well as replay; the harness sums just its timed phases. Inclusive stack shares **overlap**: an allocator sample may be building a program, and an outer VM loop can be running a syscall or nested invocation. `memmove` alone was 6–8% on the nonempty blocks and had several different callers. These are reasons to remove repeated work before rewriting the allocator or dispatch loop.

| Fresh-process experiment | 635 | 636 | 1084 | Sum of three medians | Holdout 459695102 (456 txns) |
|---|---:|---:|---:|---:|---:|
| Interleaved stock control | 6.484 s | .167 s | 7.354 s | 14.005 s | 7.858 s |
| Single program construction and decode | 5.682 s | .168 s | 6.686 s | **12.536 s (−10.5%)** | **6.239 s** |
| Inline VM step / result conversion | 6.169 s | .175 s | 7.032 s | 13.376 s (−4.5%) | 7.287 s |

Each default block saw all six orders of the three binaries; the holdout saw three orders. The interleaved controls were slower and noisier than the earlier baseline, so compare within this table. Some individual pairs regressed. In a separate full-process counter comparison, single decode retired **8.9%, 7.8%, 6.9% fewer instructions** on the three nonempty blocks; VM inlining saved **1.5%, 2.1%, 1.1%**. All 63 timing and nine counter replays matched. The timing runs also agreed on every reported non-timing per-transaction field, including stage, outcome and compute units.

`single-decode.patch` constructs one `Program` and one `Decoded` table, verifies from that table, then retains it for execution. `verifyFromTable_eq` preserves verifier errors and advancement, including the second word of `lddw`; `prepareImage_eq` covers rejected as well as accepted programs. For production, avoid duplicating verifier logic and check invalid-ELF preparation cost: the probe constructs the table even for programs the verifier will reject early.

## Additional opportunity: reuse verified images between blocks

Replay a *different* primer block, then replay the target twice in the same process, with a fresh cache versus importing matching entries from the primer. The comparison includes checking features, source bytes and owner. Medians in seconds; percentages are the median of the individual paired time reductions, not the reduction between the two column medians.

| Primer → target | Pairs | Fresh | Reuse | Paired reduction |
|---|---:|---:|---:|---:|
| 1084 → 635 | 3 | 5.197 | 4.225 | 19.8% |
| 635 → 1084 | 3 | 6.842 | 5.357 | 20.1% |
| 1084 → holdout | 3 | 5.752 | 4.676 | 17.8% |
| 635 → empty | 1 | .151 | .151 | no gain |

The import cost was 13–18 ms on the nonempty blocks. The 160, 160 and 130 shared candidates are matching entries, not counts of forced images. The nine nonempty pairs all improved; all ten primers and twenty target replays matched their bank hashes. This tests warm program images, **not** fresh-process savings or replay on a continuous real parent chain. The cold and warm savings cover some of the same work and must not be added. A production cache should bound retained images/bytes and continue to fall back on upgrades, owner changes and feature changes.

## Data and reproduction

- [Seven-run baseline and per-transaction data](../../results/20261121T123354Z_post-ed25519-perf-baseline.json); [counter, sample, A/B and input data](measurements.json).
- Host `9i`, Intel Core Ultra 9 185H, logical P-core CPU 2 (SMT sibling 1), `LEAN_NUM_THREADS=1`, `intel_pstate`/`powersave`, EPP `performance`, `kernel.perf_event_paranoid=1`. CPU affinity is not exclusive physical-core ownership.
- All nine default inputs were SHA-256 checked against `bench/blocks.json`. The holdout uses a recovered, signature-checked wire sidecar. The four epoch inputs use captured wire sidecars.
- For the default profiles, count each sample's period once per stack category. Hardware last-branch-record call stacks (`lbr`, 719 Hz) gave 3,780 / 151 / 4,600 samples, median depth 14 / 8 / 12, zero empty stacks. DWARF unwinding on this binary frequently returned empty stacks; it was not used for attribution. The epoch repeat used 139 Hz and monotonic timestamps to group samples by timed `chainStep`.
- Patches are independent experiments against `75a3088`, unless indicated. In separate checkouts, apply one patch with `git apply`, then `lake build svm-test`. `epoch-cache.patch` reproduces the first comparison; `epoch-repeat.patch` repeats it with the execution refinement in `Exec`. `cache-reuse.patch` adds `cache-ab`; `single-decode.patch` and `vm-inline.patch` use the normal `bench` entry point.
- Apply `reward-index.patch` **on top of `epoch-repeat.patch`** for the controlled reward-index experiment. Both arms use the prepared-bank program cache. The checked input sequence contains 276 / 58 / 190 / 479 signed packets.

```bash
export LEAN_NUM_THREADS=1
python3 tools/bench/bench.py run --cpu 2 --reps 7 --label baseline
B=${SVM_BENCH_BLOCKS:-"$HOME/.cache/svm-lean/bench-blocks"}
exe=.lake/build/bin/svm-test
taskset -c 2 perf stat -e cpu_core/cycles/u,cpu_core/instructions/u,cpu_core/branches/u,cpu_core/branch-misses/u,cpu_core/cache-references/u,cpu_core/cache-misses/u -- "$exe" bench "$B/block-459690635.blockctx" "$B/block-459690635.footer"
taskset -c 2 perf record -e cpu_core/cycles/u -F 719 --call-graph lbr -- "$exe" bench "$B/block-459690635.blockctx" "$B/block-459690635.footer"
perf script --ns -F comm,pid,tid,time,event,period,ip,sym,dso > block.stacks
python3 /path/to/summarize_lbr.py block.stacks
# With the corresponding probe applied:
taskset -c 2 "$exe" cache-ab "$B/block-459690635.blockctx" "$B/block-459691084.blockctx" cw  # also wc
taskset -c 2 "$exe" epoch-profile "$EPOCH_INPUTS"  # slots 461375999–461376002
taskset -c 2 "$exe" epoch-index "$EPOCH_INPUTS" cf  # repeat with fc
```
