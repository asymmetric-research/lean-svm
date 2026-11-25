import Svm.Harness.BlockTest
import Svm.Spec.Mainnet
import Svm.Test.Basic

/-! The caller performs CPI after an earlier instruction transferred lamports.
The callee either needs unavailable epoch stakes or rejects an empty ZK
instruction. Only the latter produces a fee and a commit. -/
open Svm

namespace Svm.Test.Gap

private abbrev zeros := SlotBank.zeros
private def key (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, rfl⟩

private def makeBank (elf : ByteArray) : SlotBank :=
  let rent : RentSysvar := ⟨3480, 0x4000000000000000, 0⟩
  let builtin : Account := {emptyAccount with owner := Pubkey.nativeLoader, executable := true, lamports := 1}
  let b : SlotBank :=
    { features := .ofList ([.reenable_sbpf_v0_execution, .enable_get_epoch_stake_syscall, .reenable_zk_elgamal_proof_program] ++ assumedActive.map Prod.fst), slot := 10, parentSlot := 9
      rent, epochStakes := .unavailable, epochSchedule := {}, blockhashQueue := #[(zeros 32, 5000)]
      feeRateGovernor := ⟨5000, 0, 5000, 5000, 50⟩, lamportsPerSignature := 5000
      capitalization := 20_000_000, lthash := LtHash.zero, parentBankHash := zeros 32, parentSignatureCount := 0 }
  let b := (b.put (key 1) {emptyAccount with lamports := 5_000_000}).put (key 2) {emptyAccount with lamports := 2_000_000}
  let b := (b.put Pubkey.systemProgram builtin).put Pubkey.zkElGamalProofProgram builtin
  let b := b.put (key 3) {builtin with owner := Pubkey.bpfLoader, data := elf}
  let b := (b.setSysvar Pubkey.sysvarClock (zeros 40)).setSysvar Pubkey.sysvarRent rent.encode
  {b with parentStore := b.accounts, changes := ∅}

private def transfer (gap : Bool) : Txn :=
  { version := .legacy, numSignatures := 1, numReadonlySigned := 0, numReadonlyUnsigned := 3
    staticKeys := #[key 1, key 2, key 3, Pubkey.systemProgram, if gap then key 6 else Pubkey.zkElGamalProofProgram]
    recentBlockhash := zeros 32, instrs := #[
      {programIdx := 3, accounts := #[0, 1], data := SlotBank.le 4 2 ++ SlotBank.le 8 37},
      {programIdx := 2, accounts := #[4], data := .empty}] }

private def expectError (r : BlockResult α) (expected : Halt BlockError) : IO Unit := do
  match r with
  | .error e => unless e == expected do throw (IO.userError s!"expected {repr expected}, got {repr e}")
  | .ok _ => throw (IO.userError s!"unexpected successor, expected {repr expected}")

/-- Force a cached v0 image on both sides of a feature change, then look up a
redeployment of the same length with a corrupt ELF header in the same bucket. -/
private def checkCacheChange (b : SlotBank) : IO Unit := do
  let program := b.get (key 3)
  let enabled := b.features
  let disabled : FeatureSet := {enabled with active := fun f =>
    if f == .disable_sbpf_v0_execution then true
    else if f == .reenable_sbpf_v0_execution then false else enabled.active f}
  let c := Exec.ProgramCache.build enabled #[program]
  unless (c.lookup enabled program).isSome do throw (IO.userError "expected a valid cached v0 program")
  let c := c.forFeatures disabled
  unless (c.lookup disabled program).isNone do throw (IO.userError "cached v0 program survived disable")
  let c := c.forFeatures enabled
  unless (c.lookup enabled program).isSome do throw (IO.userError "cached rejection survived reenable")
  let changed := {program with data := program.data.set! 0 0}
  unless (c.lookup enabled changed).isNone do throw (IO.userError "cached program survived redeployment")
  IO.println "Program cache: disable, reenable and changed ELF matched"

private def checkHistory (b : SlotBank) : IO Unit := do
  let good := b.get (key 3)
  let f := b.features
  let seed (a : Account) := Exec.ProgramCache.build f #[a]
  let (c, h) := Exec.ProgramHistory.select none (seed good) f
  unless (c.lookup f good).isSome do throw (IO.userError "invalid history primer")
  let disabled : FeatureSet := {f with active := fun g =>
    if g == .disable_sbpf_v0_execution then true
    else if g == .reenable_sbpf_v0_execution then false else f.active g}
  let (c, rejected) := Exec.ProgramHistory.select (some h) (seed good) disabled
  unless (c.lookup disabled good).isNone do throw (IO.userError "cross-slot feature disable ignored")
  let (c, _) := Exec.ProgramHistory.select (some rejected) (seed good) f
  unless (c.lookup f good).isSome do throw (IO.userError "cross-slot reenable kept cached rejection")
  -- Same fingerprint, changed source; then a return to the older fork. A
  -- cached success must not mask the bad ELF, nor its rejection the good one.
  let bad := {good with data := good.data.set! 0 0}
  let (c, other) := Exec.ProgramHistory.select (some h) (seed bad) f
  unless (c.lookup f bad).isNone do throw (IO.userError "wrong fork's cached success")
  let (c, _) := Exec.ProgramHistory.select (some other) (seed good) f
  unless (c.lookup f good).isSome do throw (IO.userError "wrong fork's cached rejection")
  let changedOwner := {good with owner := Pubkey.bpfLoaderUpgradeable}
  let (c, _) := Exec.ProgramHistory.select (some h) (seed changedOwner) f
  unless (c.lookup f changedOwner).isNone do throw (IO.userError "wrong cached owner")
  -- A full bucket of colliding candidates evicts the valid image. Eviction
  -- affects retained hints only, not the next slot's ability to execute it.
  let full := Exec.ProgramCache.build f (#[good] ++ Array.replicate Exec.ProgramHistory.maxEntries bad)
  let (_, evicted) := Exec.ProgramHistory.select (some h) full f
  unless evicted.entries.length == Exec.ProgramHistory.maxEntries &&
      evicted.entries.all (·.source.data != good.data) do throw (IO.userError "expected capacity eviction")
  let (c, _) := Exec.ProgramHistory.select (some evicted) (seed good) f
  unless (c.lookup f good).isSome do throw (IO.userError "evicted valid image lost")
  -- Hit the byte limit independently of the entry limit. The sources are
  -- shared in this test; each deployment is still charged its full length.
  let large := {good with data := SlotBank.zeros (1024*1024)}
  let n := Exec.ProgramHistory.maxSourceBytes / large.data.size
  let (_, limited) := Exec.ProgramHistory.select none (Exec.ProgramCache.build f (Array.replicate (n+1) large)) f
  unless limited.entries.length == n do throw (IO.userError "expected eviction by source bytes")
  IO.println "Cross-slot cache: feature change, fork switch, owner, collision and both retention limits matched"

/-- The reward certificate at slot 10 must name slot 2. With the same clock,
leader and epoch budget, changing only the certified slot must reject the block. -/
private def checkRewardCertificate (b : SlotBank) : IO Unit := do
  let some genesis := Vote.genesisCertificateAddress.bind Pubkey.ofBytes?
    | throw (IO.userError "missing genesis certificate address")
  let some inflation := Alpenglow.inflationAddress | throw (IO.userError "missing inflation address")
  let b := b.put genesis {emptyAccount with lamports := 1, data := SlotBank.le 8 0}
  let b := b.put inflation {emptyAccount with lamports := 1, data := SlotBank.le 8 1000 ++ SlotBank.le 8 32 ++ zeros 9}
  let b := {b with leaderStakes := #[{vote := key 4, node := key 5, stake := 1, blockRevenueCollector := key 5}]}
  let footer (slot : Nat) : Footer := {producerTimeNanos := 0, reward := some ⟨slot, []⟩}
  let run (slot : Nat) := executeBlock b ⟨[], zeros 32, some (footer slot)⟩
  let _ ← IO.ofExcept ((run 2).mapError reprStr)
  let .error e := run 3 | throw (IO.userError "accepted reward certificate for the wrong slot")
  let message := Harness.BlockTest.blockError e
  unless e == .failed .invalidRewardCertificate && message.startsWith "invalid block:" do
    throw (IO.userError s!"wrong reward certificate classification: {repr e}: {message}")
  let noClock := b.put Pubkey.sysvarClock emptyAccount
  expectError (noClock.applyFooter (some (footer 2))) (.gap .footerClock)
  IO.println "Footer: valid reward accepted, wrong slot rejected, missing clock reported as a gap"

/-- The certified genesis bank still follows Tower's block format. Its child
requires a footer even when there are no transactions or certificates. -/
private def checkMissingFooter (b : SlotBank) : IO Unit := do
  let b := {b with features := .ofList (.alpenglow :: assumedActive.map Prod.fst)
                   leaderStakes := #[{vote := key 4, node := key 5, stake := 1, blockRevenueCollector := key 5}]}
  let hash := zeros 32
  let block : Block := ⟨[], hash, none⟩
  let _ ← IO.ofExcept ((executeBlock b block).mapError reprStr)
  let some genesis := Vote.genesisCertificateAddress.bind Pubkey.ofBytes?
    | throw (IO.userError "missing genesis certificate address")
  let atGenesis := b.put genesis {emptyAccount with lamports := 1, data := SlotBank.le 8 b.slot}
  let parent ← IO.ofExcept ((executeBlock atGenesis block).mapError reprStr)
  let nextSlot := b.slot + 1
  let child := parent.bank.child parent.bankHash nextSlot
  let cache := Exec.ProgramCache.build child.features #[]
  let absent := executeBlock child block
  expectError absent (.failed .missingFooter)
  let .ok .rejected := Conformance.observeBlock {} absent
    | throw (IO.userError "missing footer did not produce a block rejection")
  expectError (Exec.executeBlock cache child block) (.failed .missingFooter)
  expectError (Exec.executeBlockCarrying none cache child block) (.failed .missingFooter)
  expectError (executeBlocks parent.bank parent.bankHash [(nextSlot, block)]) (.failed .missingFooter)
  let .error (.execution .missingFooter) := executeWireBlock child ⟨[], hash, none⟩
    | throw (IO.userError "wire block with no post-migration footer was not rejected")
  let time := 200_000_000
  let valid ← IO.ofExcept ((executeBlock child {block with footer := some {producerTimeNanos := time}}).mapError reprStr)
  let some clock := Alpenglow.clockAddress | throw (IO.userError "missing Alpenglow clock address")
  unless valid.bankHash.size == 32 && (valid.bank.get clock).data == SlotBank.le 8 time do
    throw (IO.userError "timestamp-only footer failed to publish producer time")

/-- The programs come from `scripts/gen_gap_programs.py`. -/
def run : IO Unit := do
  let b := makeBank (← IO.FS.readBinFile (← dataFile "gap/caller.so"))
  let b := b.put (key 6) {b.get (key 3) with data := ← IO.FS.readBinFile (← dataFile "gap/epoch.so")}
  checkCacheChange b
  checkHistory b
  checkRewardCertificate b
  checkMissingFooter b
  let invalid := {transfer false with recentBlockhash := zeros 31}
  let block (txs : List Txn) : Block := ⟨txs, zeros 32, none⟩
  let cache := Exec.ProgramCache.build b.features #[(b.get (key 3))]
  expectError (executeBlock b (block [invalid])) (.failed .rejected)
  let mixed := block [transfer true, invalid]
  expectError (executeBlock b mixed) (.gap .epochStake)
  expectError (Exec.executeBlock cache b mixed) (.gap .epochStake)
  let footer : Block := {block [] with footer := some {producerTimeNanos := 0}}
  expectError (executeBlock b footer) (.gap .footerLeader)
  expectError (Exec.executeBlocks cache b (zeros 32) [(11, footer), (12, block [invalid])]) (.gap .footerLeader)
  let some prepared := b.prepare | throw (IO.userError "prepare failed")
  let (post, [o]) ← IO.ofExcept ((executeBlockTxns prepared [transfer false]).mapError reprStr)
    | throw (IO.userError "missing CPI failure outcome")
  let some (.instructionError 1 .invalidInstructionData) := o.error
    | throw (IO.userError s!"unexpected CPI failure {repr o.error}")
  -- Transfer (150), nine caller instructions and CPI (946). Empty ZK
  -- data is rejected before any proof-specific CU charge.
  unless o.computeUnitsLeft + 1105 == o.budget.unitLimit do
    throw (IO.userError s!"unexpected CPI compute charge {o.budget.unitLimit - o.computeUnitsLeft}")
  unless o.stage == .executed && o.signatureFee == 5000 && post.executionFees == 5000 &&
      o.after[1]!.lamports == (b.get (key 2)).lamports + 37 &&
      (post.get (key 1)).lamports + 5000 == (b.get (key 1)).lamports &&
      (post.get (key 2)).lamports == (b.get (key 2)).lamports do
    throw (IO.userError "CPI did not roll back the transfer and retain only its fee")
  IO.println "CPI gap stops the block before rejection; CPI failure charges the fee and rolls back"

end Svm.Test.Gap
