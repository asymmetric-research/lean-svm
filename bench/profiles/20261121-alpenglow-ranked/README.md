# Alpenglow certificate ranking

The control (`f1b031e`) scans the candidate list twice for every validator.
The counted implementation builds a BLS-key count and a node-identity count
once, then keeps just the rows with both counts equal to one. The eligibility
rule and the final sort are shared with the spec. `uniqueRankCandidates_eq`
proves equality of the entire filtered list for arbitrary inputs.

## A certificate-dominated slot

[Slot 459690636](../../blocks.json) has no transactions but a final certificate
with 452 signers and 673 candidate validators. On `9i` (Core Ultra 9 185H,
CPU 2, `LEAN_NUM_THREADS=1`), the production refinement gave these results in
[16 alternating pairs](empty-slot.csv). Each fresh process ran `svm-test bench`
on the same files and matched the bank hash.

| Measurement | Control median | Refined median | Median paired reduction | Faster pairs |
|---|---:|---:|---:|---:|
| Footer | 205.51 ms | 194.27 ms | 7.18% | 14/16 |
| Sum of replay phases | 224.88 ms | 212.66 ms | 6.40% | 14/16 |
| Whole process, including input reads | 303.75 ms | 290.27 ms | 3.63% | 13/16 |

The two nonempty [pinned slots](../../blocks.json) have both certificates.
Four alternating control/refinement pairs per slot on the same core gave:

| Slot | Transactions | Median footer, control → refined | Median paired whole-process reduction |
|---|---:|---:|---:|
| 459690635 | 446 | 209.12 → 191.40 ms | 1.29% |
| 459691084 | 1,106 | 210.34 → 191.00 ms | 0.64% |

All 16 runs matched the expected bank hash; the non-timing transaction
fields matched within every pair. Execution time outside the footer also
varies, so the entire wall-time difference cannot be attributed to ranking.

## Continuous signed replay

The [42-block capture](../20261121-cross-slot/inputs.sha256) has 42 final
and 41 reward certificates. The sidecar tables contain 668 or 671 eligible
validators. The reward and final certificates refer to different epochs on
six blocks; the same slot's validator set cannot always serve both.

On the EPYC 9375F devbox, one thread pinned to CPU 0, the initial timing
order was control, counted probe, counted probe, control:

| Implementation | First run | Second run | Mean |
|---|---:|---:|---:|
| Control | 207.19 s | 207.31 s | 207.25 s |
| Counted probe | 210.29 s | 209.24 s | 209.77 s |

The probe was **1.21% slower** on this whole-chain comparison. All four
logs were byte-identical, with zero mismatches in bank hash, capitalization
or accounts lattice hash.

The direct uninstrumented comparison of the **proved implementation** in
opposite orders took 207.31 → 207.08 s (control first) and 207.61 → 206.48 s
(refinement first). Every log matched. Mean times were 206.90 s for the
control and 207.35 s for the refinement: no demonstrated whole-chain speedup.
In a separate same-input diagnostic run,
ranking took 1.101 s in the spec versus 0.0282 s in Exec (39.1×). All 166
rank arrays matched at every position. There are 83 certificate rankings in
the footer path and 83 more when the replay harness checks the plan. The
1.073 s saved in the diagnostic is about 0.52% of the control's whole-chain
time, so it does not imply a large overall replay gain.

## Reproduction

Build `lake build svm-test` at the control commit and with the refinement.
Keep each executable separately. The probe used before proving the replacement
used two `Std.HashMap ByteArray Nat` counts directly in a scratch copy of
`Alpenglow.ranked`; the production version uses `Option ByteArray` and `Pubkey`
keys and registers the proved replacement in `Svm/Exec/Alpenglow.lean`.

```sh
env LEAN_NUM_THREADS=1 taskset -c 2 "$BINARY" bench \
  "$BLOCKS/block-459690636.blockctx" "$BLOCKS/block-459690636.footer"
/usr/bin/time -f '%e %M' env LEAN_NUM_THREADS=1 taskset -c 0 \
  "$BINARY" mainnet-chain "$CAPTURE"
```

For a diagnostic run on the refined checkout, build a separate binary:

```sh
python3 bench/profiles/20261121-alpenglow-ranked/compare_rank.py . "$DIAGNOSTIC"
env LEAN_NUM_THREADS=1 taskset -c 0 "$DIAGNOSTIC" mainnet-chain "$CAPTURE"
```

It runs both native rank functions on each actual input, alternating which
goes first. It checks that every ranked position retains exactly the same
input row. Reported function times exclude the comparison. Whole-process
timings use the ordinary, uninstrumented binaries.
