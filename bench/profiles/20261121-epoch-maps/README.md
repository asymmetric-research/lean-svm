# Epoch reward map replay comparison

The 256-bucket table took **53.71 s** on average versus **139.24 s** for
a linear address map (**2.59×**), replaying four signed blocks across the
1067→1068 rollover. This measures the whole four-block window, including
input reads, not just map lookups.

| Implementation | First run (s) | Second run (s) | Max peak RSS (KiB) |
|---|---:|---:|---:|
| Linear association list | 139.94 | 138.54 | 3,142,524 |
| Original 256-bucket table | 53.70 | 53.72 | 3,142,376 |
| `Exec.PubkeyMap` refinement | 53.97 | 53.59 | 3,150,312 |

## Isolation and reproduction

Build `svm-test` at `05aa35b` for the original table. For the linear control,
apply [linear.patch](linear.patch) at that commit and rebuild. Only the
`Weights` representation changes: the control compares full addresses in
one list and uses a stable sort on the first byte when enumerating entries.
This preserves traversal order, last-update precedence, and the existing
once-per-snapshot vote indexing.

Use slots `461375999`–`461376002` from the [checksummed capture](../20261121-cross-slot/inputs.sha256),
with their `.blockctx`, `.footer` and `.wire` files in one directory.
Start a fresh process for each run on the same AMD EPYC 9375F, CPU 0:

```sh
/usr/bin/time -f '%e %M' env LEAN_NUM_THREADS=1 taskset -c 0 ./svm-test mainnet-chain INPUT
```

Order: original, linear, linear, original. All four logs were byte-identical:
four carried banks, zero bank-hash, capitalization or accounts-lattice-hash
mismatches per run.

Two follow-up runs of the typed map with its `Exec` refinement produced
the same logs. Mean time was **53.78 s**, within 0.2% of the original
table, with **7.8 MiB** more peak RSS.

The same refined binary replayed all **42 available signed blocks** through
slot `461376040` in 208.24 s. Its full log was byte-identical to `05aa35b`:
zero mismatches. The capture ends after 40 of 557 payout partitions.
