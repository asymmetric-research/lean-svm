import Svm.Harness.BlockTest

/-! Exercise the actual BPF call across the block-dump → bank → transaction →
VM boundary. The program returns the syscall result as its exit status. -/

open Svm Svm.Harness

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
  let ok := match want, o.unmodelled, o.result with
    | none, some "sol_get_epoch_stake: missing epoch stake data", .error .programFailedToComplete => true
    | some 0, none, .ok () => true
    | some n, none, .error (.custom k) => k.toNat == n && n != 0
    | _, _, _ => false
  unless ok do throw (IO.userError s!"key {key}, expected {want}, got {repr o.result}, gap {o.unmodelled}")

def main : IO Unit := do
  -- PrevVoteAccount protobuf: address (field 1), stake (field 3).
  let row (key stake : UInt8) := ByteArray.mk #[10, 32, key] ++ SlotBank.zeros 31 ++ ⟨#[24, stake]⟩
  let stakes ← IO.ofExcept (BlockTest.readEpochStakes
    #[(17, .bytes (row 7 37)), (17, .bytes (row 8 64)), (18, .bytes (row 7 9))])
  let bank : SlotBank :=
    { features := .ofList [.enable_get_epoch_stake_syscall], epochStakes := stakes, slot := 2, parentSlot := 1
      account := fun _ => none, parentAccount := fun _ => none, rent := .empty, epochSchedule := .empty
      blockhashQueue := #[], feeRateGovernor := ⟨0,0,0,0,0⟩, lamportsPerSignature := 0,
      capitalization := 0, lthash := .empty, parentBankHash := .empty, parentSignatureCount := 0 }
  expect bank none (some 101)
  expect bank (some 7) (some 37)
  expect bank (some 9) (some 0)
  let partialBank := {bank with epochStakes := .known 53 none}
  expect partialBank none (some 53)
  expect partialBank (some 7) none
  expect {bank with epochStakes := .unavailable} none none
  IO.println "BPF epoch stake: total, T-1 vote lookup, absent vote and incomplete snapshots passed"
