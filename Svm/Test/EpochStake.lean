import Svm.Harness.BlockTest

/-! Check stake epochs in serialized accounts and exercise `sol_get_epoch_stake`
across the block-dump → bank → transaction → VM boundary. -/

open Svm Svm.Harness

namespace Svm.Test.EpochStake

private def word (opc : U8) (dst src : Reg := 0) (imm : U32 := 0) :=
  (RawInstr.mk opc dst src 0 imm).toWord

private def query (bank : SlotBank) (key : Option UInt8) : InstrOutcome := Id.run do
  -- mov r1, 0, or construct the query key at [r10-32] on the zeroed stack.
  let args := match key with
    | none => #[word 0xb7 1]
    | some byte => #[word 0xbf 1 10, word 0x07 1 0 0xffffffe0, word 0x72 1 0 byte.toUInt32]
  let code := args ++ #[word 0x85 0 0 (symbolKey "sol_get_epoch_stake"), word 0x95]
  let image := code.foldl (fun b w => b ++ SlotBank.le 8 w.toNat) ByteArray.empty
  let l : Elf.Loaded := ⟨.v0, image, image.size, 0, 0, code.size, image.size, 0, []⟩
  let a : Admitted := ⟨.empty, #[Pubkey.zero], #[false], #[emptyAccount], {}, {stage := .executed}, none⟩
  let env := a.executionEnv bank.toBank a.before
  return bpfExecute (executeInstr env) env {keys := a.keys, accounts := a.before}
    ⟨0, #[], .empty⟩ 1000 ⟨l, l.toProgram bank.features⟩ false

private def expect (bank : SlotBank) (key : Option UInt8) (want : Option Nat) : IO Unit := do
  let o := query bank key
  let ok := match want, o.result with
    | none, .gap .epochStake => true
    | some 0, .ok () => true
    | some n, .error (.custom k) => k.toNat == n && n != 0
    | _, _ => false
  unless ok do throw (IO.userError s!"key {key}, expected {want}, got {repr o.result}")

private def checkDelegationEpochs : IO Unit := do
  let stake := 37
  let beforeEpochs := SlotBank.le 4 2 ++ SlotBank.zeros 152 ++ SlotBank.le 8 stake
  for (activation, deactivation, effectiveAtZero) in
      #[(65535, Epoch.u64Max, 0), (Epoch.u64Max, 65534, stake),
        (65534, 65536, 0), (65536, 65535, 0), (2^48 + 1, 2^48 + 2, 0)] do
    let data := beforeEpochs ++ SlotBank.le 8 activation ++ SlotBank.le 8 deactivation ++ SlotBank.zeros 20
    let account := {emptyAccount with owner := Pubkey.stakeProgram, data, lamports := stake + 10000000}
    let some s := Epoch.delegation? Pubkey.zero account | throw (IO.userError "stake account did not decode")
    let actual := (Epoch.status s 0 0 #[]).effective
    unless actual == effectiveAtZero do
      throw (IO.userError s!"activation {activation}: effective stake at epoch 0 was {actual}, expected {effectiveAtZero}")
    unless s.activation == activation && s.deactivation == deactivation do
      throw (IO.userError s!"stake epochs {(activation, deactivation)} decoded as {(s.activation, s.deactivation)}")

def run : IO Unit := do
  checkDelegationEpochs
  -- PrevVoteAccount protobuf: address (field 1), stake (field 3).
  let row (key stake : UInt8) := ByteArray.mk #[10, 32, key] ++ SlotBank.zeros 31 ++ ⟨#[24, stake]⟩
  let stakes ← IO.ofExcept (readEpochStakes
    #[(17, .bytes (row 7 37)), (17, .bytes (row 8 64)), (18, .bytes (row 7 9))])
  let bank : SlotBank :=
    { features := .ofList [.enable_get_epoch_stake_syscall], epochStakes := stakes, slot := 2, parentSlot := 1
      rent := .empty, epochSchedule := {}
      blockhashQueue := #[], feeRateGovernor := ⟨0,0,0,0,0⟩, lamportsPerSignature := 0,
      capitalization := 0, lthash := .empty, parentBankHash := .empty, parentSignatureCount := 0 }
  -- A complete store may have a partial traversal hint. Keep first
  -- occurrences in hint order, then visit the remaining live delegations.
  let stake := {emptyAccount with owner := Pubkey.stakeProgram, lamports := 1, data := SlotBank.le 4 2 ++ SlotBank.zeros 193}
  let k := Pubkey.sysvarRent
  let q := Pubkey.zero
  let withStake := (bank.put k stake).put q stake
  unless (Epoch.delegations withStake).isNone do throw (IO.userError "sparse stakes treated as complete")
  let withStake := {withStake with epochInputs.stakeOrder := some #[k, k]}
  unless (Epoch.delegations withStake).map (·.map (·.key)) == some #[k, q] &&
      (Epoch.delegations (withStake.put k emptyAccount)).map (·.map (·.key)) == some #[q] do
    throw (IO.userError "stake order hid, duplicated or resurrected a delegation")
  expect bank none (some 101)
  expect bank (some 7) (some 37)
  expect bank (some 9) (some 0)
  let partialBank := {bank with epochStakes := .known 53 none}
  expect partialBank none (some 53)
  expect partialBank (some 7) none
  expect {bank with epochStakes := .unavailable} none none
  IO.println "BPF epoch stake: total, T-1 vote lookup, absent vote and incomplete snapshots passed"

end Svm.Test.EpochStake
