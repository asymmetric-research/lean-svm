import Svm.Spec.EpochTransition
import Svm.Spec.Runtime.SlotHistory

namespace Svm.Test.AccountCodecs
open Bytes (le zeros)

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def cacheImages : IO Unit := do
  -- Check the raw syscall image as well as the decoded value. Spare bytes
  -- in a short vector are observable, and need not be zero or whole entries.
  let entry := le 8 99 ++ le 8 4 ++ le 8 5 ++ le 8 6
  let raw := le 8 1 ++ entry ++ ⟨#[0xaa, 0x7f]⟩
  let c := ({} : SysvarCache).restoreOne Pubkey.sysvarStakeHistory 1 raw
  let some e := c.stakeHistory.bind (·.entries[0]?) | throw (IO.userError "missing stake history")
  check (e.epoch == 99 && e.effective == 4 && e.activating == 5 && e.deactivating == 6 &&
    c.byId Pubkey.sysvarStakeHistory.bytes == some raw) "stake history cache changed an entry or its suffix"
  check ((c.restoreOne Pubkey.sysvarStakeHistory 1 (le 8 2 ++ entry)).stakeHistory.isNone)
    "truncated stake history accepted"
  let clock := le 8 1 ++ le 8 (2^64-2) ++ le 8 3 ++ le 8 4 ++ le 8 (2^64-1)
  let c := c.restoreOne Pubkey.sysvarClock 1 (clock.push 7)
  let some v := c.clock | throw (IO.userError "missing clock")
  check (v.epochStartTimestamp == -2 && v.unixTimestamp == -1 &&
    c.byId Pubkey.sysvarClock.bytes == some clock) "clock timestamps or cache truncation changed"
  let rent := (le 8 3480 ++ le 8 0x7ff8000000000123).push 50
  check ((c.restoreOne Pubkey.sysvarRent 1 rent).byId Pubkey.sysvarRent.bytes == some rent)
    "rent normalized the threshold's NaN payload"

private def accountUpdates : IO Unit := do
  let current := le 8 21 ++ le 8 32 ++ le 8 2
  let previous := le 8 13 ++ le 8 16 ++ le 8 1
  let raw := current.push 1 ++ previous
  let some s := EpochInflationAccount.decode raw | throw (IO.userError "missing inflation budgets")
  check ((s.forEpoch 1).map (·.maxReward) == some 13 && (s.forEpoch 2).map (·.slotsPerEpoch) == some 32 &&
    s.encode == raw && (EpochInflationAccount.decode (raw.push 0)).isNone &&
    (EpochInflationAccount.decode (current.push 1)).isNone &&
    (EpochInflationAccount.decode (current.push 2)).isNone) "inflation budget selection or length/tag check"
  let d := storeLE (ByteArray.mk (Array.replicate 205 0xa5)) 0 2 4
  let out := StakeDelegation.writeReward d 1025 2049 (some 17)
  let some stake := StakeDelegation.decode out | throw (IO.userError "missing delegation")
  check (stake.amount == 1025 && stake.deactivation == 17 && stake.observed == 2049 &&
    out.extract 0 156 == d.extract 0 156 && out.extract 164 172 == d.extract 164 172 &&
    out.extract 180 188 == d.extract 180 188 && out.extract 196 out.size == d.extract 196 d.size)
    "stake payout damaged unrelated fields or trailing account bytes"

private def slotRing : IO Unit := do
  -- One packed word, a non-default bit length, two spare account bytes.
  let raw := ByteArray.mk #[1] ++ le 8 1 ++ le 8 (2^64-1) ++ le 8 64 ++ le 8 63 ++ ⟨#[7, 9]⟩
  let some s := SlotHistory.decode raw | throw (IO.userError "missing slot history")
  let some next := s.record 65 | throw (IO.userError "slot ring update failed")
  let expected := ByteArray.mk #[1] ++ le 8 (1 : Nat) ++ le 8 (2^63-2) ++ le 8 64 ++ le 8 66 ++ ⟨#[7, 9]⟩
  check (next.encode == expected && (SlotHistory.decode (raw.set! 1 2)).isNone)
    "slot history wraparound, unused bytes or word count"
  let some unallocated := SlotHistory.decode (zeros 17) | throw (IO.userError "missing empty BitVec")
  check ((unallocated.record 1).isNone) "allocated a slot history in an undersized account"

deriving instance BEq for System.Instruction

private def systemPayloads : IO Unit := do
  let base := Pubkey.voteProgram
  let owner := Pubkey.stakeProgram
  let seed := "seed".toUTF8
  let cases : Array System.Instruction := #[
    .createAccount 501 1024 owner, .assign owner, .transfer 501, .createAccountWithSeed base seed 501 1024 owner,
    .advanceNonceAccount, .withdrawNonceAccount 501, .initializeNonceAccount base, .authorizeNonceAccount owner,
    .allocate 1024, .allocateWithSeed base seed 1024 owner, .assignWithSeed base seed owner,
    .transferWithSeed 501 seed owner, .upgradeNonceAccount, .createAccountAllowPrefund 501 1024 owner]
  for (ix, tag) in cases.zipIdx do
    check (ix.encode.extract 0 4 == le 4 tag && System.decode ix.encode == some ix) s!"system payload {tag}"

def run : IO Unit := do
  cacheImages
  accountUpdates
  slotRing
  systemPayloads

end Svm.Test.AccountCodecs
