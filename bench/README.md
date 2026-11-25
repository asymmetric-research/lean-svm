# Block replay benchmark

How long the model takes to replay a mainnet block and arrive at its bank
hash.  One block per process; one thread on `--cpu` unless `--threads N
--cpus LIST` lets the parallel signature checks and account hashing use more
cores.

    python3 tools/bench/bench.py run --label "what changed" [--reps 3] [--perf]
    python3 tools/bench/bench.py report        # writes bench/report.html
    python3 tools/bench/bench.py list

* `blocks.json` lists the blocks with their SHA-256.  The files are large
  and live outside the repository, in `$SVM_BENCH_BLOCKS` or
  `~/.cache/svm-lean/bench-blocks`.  They are block dumps made by Firedancer
  with `tools/fd_oracle/replay_dump.patch` (`[capture] dump_block_to_pb`):
  `block-<slot>.blockctx`, `block-<slot>.footer` and `block-<slot>.wire`.
  For the three historical benchmark inputs, recover the signed packets once:

      for f in "$SVM_BENCH_BLOCKS"/*.blockctx; do
          .lake/build/bin/svm-test recover-wire "$f" "${f%.blockctx}.wire"
      done

  Set `SVM_BENCH_BLOCKS` to the directory above before running this loop.
  Recovery fails unless every signature verifies; it is outside the timed
  run. The `verify` phase measures wire admission, including comparison to
  the dumped transactions. Older measurements started after admission.
* `results/` holds one JSON file per run: the git commit, machine and
  toolchain, the time of every phase per repetition, and per transaction the
  fastest time seen, with its compute units and programs.  Runs are compared
  by block name, so a block must not change under the same name.
* `report.html` is generated from all of `results/`.  Pick a run and a
  baseline; it shows the totals over time, the phases, each transaction's
  time against its compute units, the cost per program and the slowest
  transactions with their change against the baseline.

A run checks the bank hash of every block.  A result with a mismatch is
recorded and marked invalid: a faster model that computes something else is
not an improvement.

Times vary with the machine; compare runs from the same host.  `--cpu N`
chooses the core the process is pinned to.

The paired `ed25519-{before,after}` runs on `9i` measure the proved
replacements in `Svm/Exec/Ed25519.lean`: three interleaved repetitions per
binary, on CPU 2. Median wire admission fell from 0.91 to 0.20 s on the
446-transaction block and from 2.32 to 0.51 s on the 1,106-transaction
block. The sum of median block times fell from 15.25 to 11.82 s; all
18 bank hashes matched.

The [post-Ed25519 performance study](profiles/20261121-post-ed25519/README.md)
compares fresh-process replay, reuse of verified programs, and continuous
replay through an epoch boundary, with hardware counters and checked A/B runs.

The [cross-slot cache benchmark](profiles/20261121-cross-slot/README.md)
measures verified-image reuse and peak memory on 42 consecutive signed blocks.

The [epoch map benchmark](profiles/20261121-epoch-maps/README.md) compares
linear and bucketed address maps on four signed blocks spanning rollover.

The [Alpenglow ranking benchmark](profiles/20261121-alpenglow-ranked/README.md)
measures counted validator uniqueness on certificate-bearing blocks.
