# Bounded program-image reuse in continuous replay

`mainnet-chain` carries a generation of certified thunks separately from the
bank and write journal. Slot-local lookups still consult the actual account.
The history keeps only candidates present in the latest slot, capped at 256
entries and 32 MiB of source bytes. The cap is not a process RSS limit.

## Results

| Binary | First run | Second run | Peak RSS, max of runs |
|---|---:|---:|---:|
| Slot-local cache (`24c71a0`) | 218.15 s | 216.64 s | 3,520,736 KiB |
| Cross-slot cache (`7823b8d`) | 202.60 s | 202.73 s | 3,578,008 KiB |

Mean wall time fell **217.40 → 202.67 s (6.8%)**, with **56 MiB more peak
RSS**. Each of the four timing runs matched all 42 bank hashes, capitalization
and final accounts lattice hashes; the per-slot replay logs were byte-identical.
This measures the captured window including rollover, not the complete
reward-distribution interval.

The diagnostic runs counted **3,523 → 2,450 actual image preparations** (1,073 fewer; 30.5%). In the carried run, **1,073** already-prepared images (counted once per thunk per slot) served **15,995** lookups. Both diagnostic runs also matched every block.

## Checks

- `ProgramHistory.select_features_ne`: changing either feature field makes
  selection identical to starting without a history. A compact snapshot
  lets long-lived thunks capture the feature table instead of a bank.
- `ProgramHistory.select_lookup_eq`: for any seed, history, executing
  environment and source account, lookup agrees with `readyProgram`.
  The full owner/byte comparison guards imported entries, including
  rejections. The decoded-word invariant is carried by `Image` itself.
- `executeBlockCarrying_eq` and `wireBlock_eq_carrying`: erasing the cache
  preserves the block outcome or the exact modelling gap/error, and the
  signed packet projection used by replay.
- `chainTraceCarrying_eq`: induction over any sequence of captured
  contexts, footers and packets, starting from any parent and any history.
  Erasing the cache preserves the sequence of complete `ChainStep`s or
  the first error. This includes admission, footer checks and the sparse
  account write journal; there is no hit-rate or cache-origin assumption.

## Measurement method

The control is `24c71a0` (already using prepared-bank caches and the proved
reward indexes). Both binaries run `mainnet-chain` on slots `461375999`
through `461376040`, starting without history or a carried bank. Use a
fresh process each time, one Lean thread and the same pinned logical CPU.
`/usr/bin/time -f '%e %M'` records elapsed seconds and peak RSS in KiB.
Order: control, carried, carried, control.
Host: AMD EPYC 9375F devbox, logical CPU 0. [Input SHA-256s](inputs.sha256)
cover all 126 files; [measurements](measurements.json) include binary hashes.

Two additional runs count calls instead of measuring speed. The diagnostic
script recompiles a **copy** of the generated program-cache C module and
links an instrumented binary. It counts full `prepareImage` evaluations
(including rejections) and reads of imported thunks which already held an
image **before the current slot**. A distinct reuse is counted once per
thunk per slot, even if many instructions or CPI calls read it. Unforced
candidates that are transferred but never used do not count.

```sh
# Run once for each built checkout. The two checkouts use the pinned Lean toolchain.
python3 count_images.py "$CHECKOUT" "$DIAGNOSTIC_BINARY"
LEAN_NUM_THREADS=1 taskset -c "$CPU" "$DIAGNOSTIC_BINARY" mainnet-chain "$CAPTURE"
```
