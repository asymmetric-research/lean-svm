import Refinement.Instruction
import Svm.Spec.Runtime.ProgramLoad
import Svm.Proof.SyscallAccounts
import ProofVM.Examples.Elf.PToken

set_option autoImplicit false

/-! Bind the program used by both proofs to the verified and relocated ELF
selected by main's loader for the pinned feature set. -/
namespace Svm.Examples.PToken.Pinned
open Svm.VMRefinement
namespace Legacy
export ProofVM.Examples.Elf.PToken (elf loaded prog)
end Legacy

def features : FeatureSet := .ofList [.get_sysvar_syscall_enabled, .enable_get_epoch_stake_syscall]

private def v0Image (l : ProofVM.Elf.Loaded) : Elf.Loaded :=
  ⟨.v0, l.image, l.rodataSz, l.textAt, l.textOff, l.textCnt, l.textSz, l.entryPc, l.calldests⟩

def loaded := v0Image Legacy.loaded

def ready : ReadyProgram := ⟨loaded, loaded.toProgram features⟩
def account : Account := {data := Legacy.elf, lamports := 1, owner := Pubkey.bpfLoader, executable := true}

deriving instance DecidableEq for Elf.Loaded

theorem load_verified : loadProgram features account = some loaded := by native_decide

theorem ready_verified : readyProgram features account = some ready := by
  simp [readyProgram, load_verified, ready]

theorem covered : ready.program.text.all wordAgrees = true := by native_decide

/-- Every syscall the pinned image can execute preserves the host account table. -/
theorem syscall_table : ready.program.callsOnly keepsAccountTableKey = true := by native_decide

private theorem textWord (b : ByteArray) (o : Nat) :
    (UInt64.ofNat (Elf.rd b o 8)).toBitVec = BitVec.ofNatLT (ProofVM.Elf.rd b o 8) (ProofVM.Elf.rd_lt b o 8) := by
  apply BitVec.eq_of_toNat_eq
  change (UInt64.ofNat (Elf.rd b o 8)).toNat = ProofVM.Elf.rd b o 8
  exact Nat.mod_eq_of_lt (Elf.rd_lt b o 8)

private theorem image_program (l : ProofVM.Elf.Loaded) (v0 : l.version = .v0) :
    program ((v0Image l).toProgram features) = l.toProgram ProofVM.Compiled.features := by
  have text : (v0Image l).textWords.map UInt64.toBitVec = l.textWords := by
    unfold Elf.Loaded.textWords ProofVM.Elf.Loaded.textWords
    rw [Array.map_map]
    apply congrArg (Array.map · (Array.range l.textCnt))
    funext i; exact textWord _ _
  have fields (a b : ProofVM.Program) (v : a.version = b.version) (t : a.text = b.text)
      (entry : a.entryPc = b.entryPc) (off : a.textOff = b.textOff) (dest : a.isCalldest = b.isCalldest)
      (sys : a.isSyscall = b.isSyscall) (va : a.vasAdjust = b.vasAdjust) : a = b := by
    cases a; cases b; cases v; cases t; cases entry; cases off; cases dest; cases sys; cases va; rfl
  apply fields (program ((v0Image l).toProgram features)) (l.toProgram ProofVM.Compiled.features)
  · exact v0.symm
  · exact text
  · rfl
  · change l.textOff = if l.version.lowerRodataVaddr then 0 else l.textOff
    rw [v0]; rfl
  · rfl
  · funext key
    have names : (registeredSyscalls features false).map symbolKey =
        (ProofVM.registeredSyscalls ProofVM.Compiled.features false).map ProofVM.symbolKey := by decide +kernel
    change ((registeredSyscalls features false).map symbolKey).contains _ =
      ((ProofVM.registeredSyscalls ProofVM.Compiled.features false).map ProofVM.symbolKey).contains _
    rw [names]; rfl
  · rfl

theorem program_eq : program ready.program = Legacy.prog := image_program Legacy.loaded rfl

end Svm.Examples.PToken.Pinned
