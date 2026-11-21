# Finding a SIMD in the executable spec

Search for the four-digit identifier, e.g. `git grep -n SIMD-0291 -- 'Svm/Spec/*.lean'`.
`git log --grep=SIMD-0291` finds the annotation commit. A reference identifies a
rule, not a claim that every clause or historical activation is modelled.

**Coverage as of 2026-11-20.** The [SIMD mirror](https://simd.mixy.one/) listed
79 documents as *Activated*. Eleven more documents had at least one gate
[active on mainnet, testnet or devnet](https://simd.mixy.one/feature-gates):
0083, 0317, 0326, 0337, 0384, 0433, 0437, 0449, 0460, 0512 and 0599.
The table covers that union. For multi-gate proposals this does not imply all
gates have activated. Proposal text is from the [upstream documents at
6cf17cb](https://github.com/solana-foundation/solana-improvement-documents/tree/6cf17cb7138d3fac03f5b637c1fde91a00fb48fc/proposals).
The model's [mainnet baseline](Mainnet.lean) and [client pin](../../PINS) are separate.

| Where to read the rule | SIMD numbers |
| --- | --- |
| [Signed messages](Txn/Wire.lean), [write-lock demotion](Txn/Message.lean), [budget](Txn/ComputeBudget.lean), [nonce and account loading](Txn/Execute.lean), [transaction order](Chain.lean) | 0083, 0105, 0160, 0170, 0186, 0191, 0242, 0385, 0406 |
| [Precompiles](Program/Precompile.lean), [dispatch and failure metering](Runtime/Executor.lean), [ZK proofs](Program/ZkElGamal.lean), [prefunded creation](Program/System.lean) | 0075, 0152, 0153, 0159, 0162, 0182, 0312 |
| [ISA version predicates](Sbpf/Version.lean), [opcode decoding](Sbpf/Decode.lean), [strict ELF headers](Loader/Elf.lean), [loader instructions](Program/LoaderV3.lean) | 0093, 0166, 0173, 0174, 0178, 0189, 0377, 0431, 0433 |
| [Program input](Runtime/Serialize.lean), [account regions](Runtime/AccountRegions.lean), [initial registers](Runtime/Executor.lean), [CPI](Syscall/Cpi.lean) | 0267, 0321, 0339, 0449, 0459, 0460 |
| [Sysvar access](Syscall/Runtime.lean), [BN254](Syscall/AltBn128.lean), [curve operations](Syscall/Curve.lean), [Poseidon](Syscall/Poseidon.lean), [SHA-512](Syscall/Hash.lean) | 0047, 0127, 0129, 0133, 0137, 0222, 0284, 0302, 0334, 0359, 0388, 0512 |
| [Vote instructions](Program/Vote.lean), [vote account layout](Program/VoteState.lean), [leaders](Leaders.lean), [validator admission](EpochTransition.lean) | 0033, 0079, 0138, 0180, 0185, 0357, 0387 |
| [Partition payouts and commission](EpochRewards.lean), [stake activation](EpochStake.lean), [collector deposits](Block.lean), [rent transitions](Txn/RentState.lean), [rent parameters](EpochTransition.lean) | 0084, 0085, 0096, 0118, 0175, 0183, 0194, 0232, 0249, 0291, 0391, 0392, 0437, 0599 |
| [Slot duration and budgets](SlotParams.lean), [block and per-account CU limits](Txn/Cost.lean) | 0207, 0256, 0286, 0306, 0458, 0525 |
| [Core BPF execution](Runtime/ProgramLoad.lean), [feature-program installation](EpochTransition.lean), [ProgramData migration checks](EpochMigration.lean) | 0088, 0089, 0128, 0140, 0148, 0196, 0266, 0444, 0490 |
| [Accounts lattice hash](Hash/LtHash.lean), [bank hash](Block.lean), [Alpenglow footer](Alpenglow.lean), [recorded migration slot](Program/Vote.lean) | 0215, 0223, 0326, 0384 |
| **Input boundaries:** [decoded epoch stakes](EpochStake.lean) and [lattice accumulator](SlotBank.lean), not snapshot archives; [signed packets](WireBlock.lean), not shred or handover-marker validation; [leader schedule](Leaders.lean), not the Turbine shuffle | 0149, 0220, 0313, 0317, 0332, 0337, 0340 |

For programs delivered as ELF, the runtime executes the bytes in the bank;
there is no native Lean implementation of every instruction in those programs.
Likewise Alpenglow footer *effects* are in scope, but running Votor or deciding
the consensus migration handoff is not.

### When the proposal and the client differ

The comments at the relevant rules identify the behavior Lean follows. For example:

* **SIMD-0033:** the document selects eight credits; the
  [Firedancer vote constant](https://github.com/firedancer-io/firedancer/blob/1cebc9c1da1c3f52749baf2c370846766d490089/src/flamenco/runtime/program/fd_vote_program.h)
  is sixteen. The two-slot grace period is unchanged.
* **SIMD-0152:** the document calls for rejecting zero signatures. The
  [Firedancer precompiles](https://github.com/firedancer-io/firedancer/blob/1cebc9c1da1c3f52749baf2c370846766d490089/src/flamenco/runtime/program/fd_precompiles.c)
  retain the historical empty-list cases for Ed25519 and secp256k1.
* **SIMD-0189:** the document permits a segment offset equal to file length;
  the [strict loader](https://github.com/firedancer-io/firedancer/blob/1cebc9c1da1c3f52749baf2c370846766d490089/src/ballet/sbpf/fd_sbpf_loader.c)
  requires it to be strictly smaller.
* **SIMD-0291:** the document floors both reward shares independently.
  [Firedancer](https://github.com/firedancer-io/firedancer/blob/1cebc9c1da1c3f52749baf2c370846766d490089/src/flamenco/rewards/fd_rewards.c)
  and [Agave](https://github.com/firedancer-io/agave/blob/c8630b6b3666711203d53c82e5f14ed68c0917f1/runtime/src/inflation_rewards/mod.rs)
  floor the staker's share, then give the remainder to the voter.
