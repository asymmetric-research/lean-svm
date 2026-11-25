import Svm.Harness.MainnetBlock
import Svm.Test.Basic

/-! Exercise the same captured rows as a fixture, sparse dump, and epoch
snapshot. Only the fixture convention may fill an unreported feature. -/
open Svm Svm.Harness

namespace Svm.Test.BlockCapture

private def checkRecordedAbsence (ctx : ByteArray) (setup : BlockSetup) : IO Unit := do
  let bank := setup.bank
  let some genesis := Vote.genesisCertificateAddress.bind Pubkey.ofBytes? | throw (IO.userError "missing migration PDA")
  let side := "FDFOOT01".toUTF8 ++ SlotBank.le 8 bank.slot ++ SlotBank.zeros (32 + LtHash.size + 8)
  let wire := "SVMWIRE1".toUTF8
  let expect {α : Type} (msg : String) (result : Except String α) : IO Unit :=
    match result with
    | .error e => unless e == msg do throw (IO.userError s!"expected {msg}, got {e}")
    | .ok _ => throw (IO.userError s!"expected {msg}")
  expect "truncated sidecar" (MainnetBlock.check ctx side wire)
  let absent := side.push 0
  expect "unexpected data after absent footer" (MainnetBlock.check ctx (absent.push 1) wire)
  let rejected := BlockTest.blockError (.failed .missingFooter)
  expect rejected (MainnetBlock.check ctx absent wire)
  expect rejected (MainnetBlock.checkExecutionOnly ctx absent)
  -- Prepend a zero-lamport AccountState for the certificate. The first
  -- observation wins within a capture; a carried parent overrides it.
  let row := ByteArray.mk #[10, 32] ++ genesis.bytes ++ ⟨#[50, 32]⟩ ++ Vote.alpenglowFeatureId
  let withoutCert := ByteArray.mk #[18, UInt8.ofNat row.size] ++ row ++ ctx
  expect "unmodelled: block without footer" (MainnetBlock.check withoutCert absent wire)
  let parent := { bank with slot := bank.parentSlot }
  let parent := parent.put genesis {emptyAccount with lamports := 1, data := SlotBank.le 8 (parent.slot - 1)}
  let chain : MainnetBlock.Chain :=
    { bank := parent, bankHash := bank.parentBankHash, epochSource := setup.epochSource
      known := ({} : Std.HashSet ByteArray).insert genesis.bytes }
  expect rejected (MainnetBlock.chainStep (some chain) withoutCert absent wire)

def run : IO Unit := do
  let ctx ← IO.FS.readBinFile (← dataFile "epoch/epoch.ctx")
  let some input := Pb.decode ctx | throw (IO.userError "invalid context")
  let capture ← IO.ofExcept (BlockCapture.decode input)
  checkRecordedAbsence ctx (← IO.ofExcept capture.replaySetup)
  let .epoch _ ns year := capture.header | throw (IO.userError "expected full epoch header")
  match BlockCapture.decode (input.filter (·.1 != 104)) with
  | .error "incomplete epoch capture header" => pure ()
  | _ => throw (IO.userError "expected an incomplete epoch header error")

  let omitted := Feature.reenable_sbpf_v0_execution
  let absent := Feature.disable_sbpf_v0_execution
  let stake := Pubkey.systemProgram
  let row (key owner : Pubkey) (n : Nat) (data : ByteArray := .empty) : AcctState :=
    ⟨key, n, false, owner, some data⟩
  let sysvars := capture.accountRows.filter fun a =>
    a.address == Pubkey.sysvarRent || a.address == Pubkey.sysvarEpochSchedule
  let rows := sysvars ++ #[row absent.address Pubkey.featureProgram 0,
    row absent.address Pubkey.featureProgram 100, -- the first observation wins
    row Pubkey.sysvarLastRestartSlot Pubkey.sysvarOwner 1 (SlotBank.le 8 7),
    row stake Pubkey.stakeProgram 42]
  let ordinary := {capture with header := .ordinary [omitted, absent] ns, accountRows := rows}
  let fixture ← IO.ofExcept ordinary.fixtureBank
  let replay ← IO.ofExcept ordinary.replayBank
  unless fixture.epochSource == .fixtureConvention && replay.epochSource == .sparseDump &&
      fixture.bank.epochInputs.featuresComplete && !replay.bank.epochInputs.featuresComplete &&
      fixture.bank.epochInputs.stakeOrder == some #[stake] && replay.bank.epochInputs.stakeOrder.isNone do
    throw (IO.userError "fixture assumptions leaked into sparse replay")
  unless (fixture.bank.get omitted.address).owner == Pubkey.featureProgram &&
      !(fixture.captured.observed.contains omitted.address.bytes) && (replay.bank.account omitted.address).isNone &&
      (fixture.bank.account absent.address).isNone && fixture.captured.observed.contains absent.address.bytes do
    throw (IO.userError "confused an unreported feature with an explicitly absent one")
  unless fixture.bank.hardForks.isEmpty && replay.bank.hardForks == [(7, 1)] do
    throw (IO.userError "last-restart hint applied to the wrong bank")

  let full := {ordinary with header := .epoch (Array.replicate Feature.all.size 0) ns year}
  let fullFixture ← IO.ofExcept full.fixtureBank
  let fullReplay ← IO.ofExcept full.replayBank
  for seed in [fullFixture, fullReplay] do
    unless seed.epochSource == .epochSnapshot && seed.bank.epochInputs.featuresComplete &&
        seed.bank.epochInputs.stakeOrder == some #[stake] && seed.bank.features.active omitted &&
        (seed.bank.account omitted.address).isNone do
      throw (IO.userError "full epoch input was synthesized or lost its authority")

  -- A sidecar with no validator keys cannot initialize this sparse bank.
  -- The full snapshot (or a parent already carrying it) supplies its own keys.
  let noKeys : MainnetBlock.Side :=
    { slot := capture.slot, bankHash := .empty, lthash := .empty, capitalization := 0
      footer := some {producerTimeNanos := 0}, post := #[] }
  let sparseSetup := ordinary.withTxns replay #[]
  match MainnetBlock.withBls {noKeys with footer := none} sparseSetup with
  | .error "unmodelled: block without footer" => pure ()
  | _ => throw (IO.userError "footerless sparse replay inferred migration")
  match MainnetBlock.withBls noKeys sparseSetup with
  | .error e => unless e.startsWith "validator sets differ" do throw (IO.userError e)
  | .ok _ => throw (IO.userError "sparse bootstrap accepted a missing validator table")
  let _ ← IO.ofExcept (MainnetBlock.withBls noKeys (full.withTxns fullReplay #[]))
  let _ ← IO.ofExcept (MainnetBlock.withBls noKeys sparseSetup (some .epochSnapshot))

  -- Deleting an already absent stake is still an authoritative write. The
  -- next capture disagrees about it and the feature, and supplies an unseen sysvar.
  let carried := {emptyAccount with lamports := 23}
  let start := {fullReplay.bank with parentStore := (fullReplay.bank.parentStore.erase stake).erase Pubkey.sysvarLastRestartSlot}
  let bank := (start.put stake emptyAccount).put absent.address carried
  let chain : MainnetBlock.Chain :=
    { bank := {bank with capitalization := 999}, bankHash := SlotBank.zeros 32
      epochSource := .epochSnapshot
      known := bank.changes.foldl (fun keys k _ => keys.insert k.bytes) {} }
  let child := chain.replayChild (chain.bank.slot+1) replay.captured
  unless (child.account stake).isNone && (child.get absent.address).lamports == 23 &&
      (child.get Pubkey.sysvarLastRestartSlot).data == SlotBank.le 8 7 && child.capitalization == 999 &&
      child.epochInputs.featuresComplete do
    throw (IO.userError "sparse dump replaced carried state or resurrected a deletion")
  let post := child.put absent.address {carried with lamports := 24}
  let parentRead := fun (view : BlockTest.LookupTableView) =>
    (((view.txnBank post post.sysvars).parentAccount absent.address).map (·.lamports)).getD 0
  unless parentRead .currentTransaction == 24 && parentRead .parentSlot == 23 do
    throw (IO.userError "lookup tables read the wrong parent view")
  IO.println "Block capture: fixture, sparse replay, epoch snapshot, carried deletions and parent lookup views matched"

end Svm.Test.BlockCapture
