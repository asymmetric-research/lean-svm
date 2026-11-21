import Svm.Spec.Loader.Elf
import Svm.Spec.Sbpf.Verify
import Svm.Spec.Syscall.Registry
import Svm.Spec.Runtime.Context
import Svm.Spec.Runtime.LoaderState

/-!
# Loading programs

From an account to a verified VM program, for execution and for
deployment.

Core BPF programs (SIMD-0088) execute the ELF installed in the bank.
This is how the model runs Address Lookup Table (SIMD-0128), Config
(SIMD-0140), and Stake (SIMD-0196), including Stake's MoveStake and
MoveLamports (SIMD-0148) and its v5 upgrade (SIMD-0490). The historical
installation of those images is not replayed here. Likewise SIMD-0266
changes the SPL Token binary, not SVM instruction dispatch.

Models: Firedancer `fd_prog_info` and the program cache load
(`src/flamenco/progcache`), `fd_deploy_program`
(`src/flamenco/runtime/program/fd_bpf_loader_program.c`).
-/

namespace Svm

/-- The VM program for a loaded ELF under the given features (Firedancer:
program cache record and `fd_vm_init`). -/
def Elf.Loaded.toProgram (l : Elf.Loaded) (f : FeatureSet) (deploy : Bool := false) : Program :=
  let keys := (registeredSyscalls f deploy).map symbolKey
  let dests : Array Bool := l.calldests.foldl (init := Array.replicate l.textCnt false)
    fun a pc => if pc < l.textCnt then a.set! pc true else a
  { version := l.version, text := l.textWords, entryPc := l.entryPc
    textOff := if l.version.lowerRodataVaddr then 0 else l.textOff
    isCalldest := fun pc => dests.getD pc false
    isSyscall := fun k => keys.contains (UInt32.ofNat k.toNat)
    vasAdjust := f.active .virtual_address_space_adjustments }

/-- Firedancer `fd_vm_validate` on a loaded program: the text is a whole
number of instructions and passes the verifier. -/
def Elf.Loaded.valid (l : Elf.Loaded) (f : FeatureSet) (deploy : Bool) : Bool :=
  l.textSz % 8 = 0 && (verify (l.toProgram f deploy)).isOk

/-- Firedancer `fd_prog_info` and the program cache load: locate the ELF in
the account holding it, load it without deployment checks and verify it.
`none` means "Program is not deployed". -/
def loadProgram (f : FeatureSet) (acct : Account) : Option Elf.Loaded := do
  let elf ←
    if acct.owner = Pubkey.bpfLoaderUpgradeable then do
      if acct.data.size < programdataMetadataSize then none
      let .programData .. ← LoaderState.decode acct.data | none
      some (acct.data.extract programdataMetadataSize acct.data.size)
    else if acct.owner = Pubkey.bpfLoader || acct.owner = Pubkey.bpfLoaderDeprecated then
      some acct.data
    else none
  let l ← (Elf.load (Elf.configFor f false) elf).toOption
  if l.valid f false then some l else none

/-- A program ready to run: the loaded ELF and the VM program made from it
(Firedancer: a program cache record). -/
structure ReadyProgram where
  loaded : Elf.Loaded
  program : Program

/-- `loadProgram`, with the VM program for execution. -/
def readyProgram (f : FeatureSet) (acct : Account) : Option ReadyProgram :=
  (loadProgram f acct).map fun l => { loaded := l, program := l.toProgram f }

/-- Firedancer `fd_deploy_program`: an ELF may be deployed if it loads
under the deployment rules and passes the verifier.  `requireV3` restricts
deployment to sBPF v3+ (SIMD-0500, `disable_sbpf_v0_v1_v2_deployment`).

`f` supplies the versions and syscall registry at the visibility slot.
The VM itself uses the memory configuration of the executing slot. -/
def deployable (f : FeatureSet) (elf : ByteArray) (requireV3 : Bool) (current : FeatureSet := f) : Bool :=
  let cfg := Elf.configFor f true
  let cfg := if requireV3 then { cfg with minVersion := 3 } else cfg
  match Elf.load cfg elf with
  | .error _ => false
  | .ok l => l.textSz % 8 == 0 && (verify {l.toProgram f true with
      vasAdjust := current.active .virtual_address_space_adjustments}).isOk

end Svm
