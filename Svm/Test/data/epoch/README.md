These vectors use Firedancer and `firedancer-io/test-vectors` at the revisions in `PINS`.
Only the initial block context is stored. Each row of `*.expected` is a slot,
block height, capitalization, cumulative distributed inflation rewards,
epoch-rewards active flag, and bank hash from Firedancer.

* `epoch`: an initial bank based on `edge_case_rounding.fix`, with a pending
  `remove_runtime_float_ops` account. The chain crosses the epoch boundary,
  skips two slots, distributes the stake rewards, and executes one more block.
* `resume`: an active rewards snapshot with earned vote credits and two
  nonempty payout partitions. Restart calculates the plan once, then pays
  each partition from the same fork.

To regenerate both (the scratch directory is for a fresh source extraction/build):

```sh
python3 tools/fd_oracle/gen_epoch_chain.py <firedancer> <test-vectors> <scratch-dir> Svm/Test/data/epoch
```

The observer in `tools/fd_oracle/epoch_chain.inc` clones and finalizes real
Firedancer banks. It does not consume account states, payout amounts or
hashes from Lean. `Svm/Test/EpochChain.lean` replays the chains on Lean's own banks
(`lake test`).
