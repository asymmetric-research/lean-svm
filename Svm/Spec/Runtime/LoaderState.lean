import Svm.Spec.Runtime.Pubkey
import Svm.Spec.Sbpf.Memory

/-!
# Upgradeable loader account state

Models: Firedancer `fd_bpf_state_decode`
(`src/flamenco/runtime/program/fd_bpf_loader_program.h`).
Agave: `solana_loader_v3_interface::state::UpgradeableLoaderState` (bincode).

A deployed upgradeable program is two accounts: the program account, which
names its program-data account, and the program-data account, whose first
45 bytes are this header followed by the ELF.
-/

namespace Svm

inductive LoaderState where
  | uninitialized
  | buffer (authority : Option Pubkey)
  | program (programdata : Pubkey)
  | programData (slot : Nat) (authority : Option Pubkey)

/-- `UpgradeableLoaderState::size_of_programdata_metadata()`. -/
def programdataMetadataSize : Nat := 45

namespace LoaderState

/-- An optional pubkey at `off`: tag byte 0 or 1, then the key. -/
def decodeOptKey (d : ByteArray) (off : Nat) : Option (Option Pubkey) :=
  if d.size < off + 1 then none
  else match (d.get! off).toNat with
    | 0 => some none
    | 1 => if d.size < off + 33 then none else (Pubkey.ofBytes? (d.extract (off + 1) (off + 33))).map some
    | _ => none

/-- Bincode decoding; trailing bytes are ignored. -/
def decode (d : ByteArray) : Option LoaderState :=
  if d.size < 4 then none
  else match loadLE d 0 4 with
    | 0 => some .uninitialized
    | 1 => (decodeOptKey d 4).map .buffer
    | 2 => if d.size < 36 then none else (Pubkey.ofBytes? (d.extract 4 36)).map .program
    | 3 => if d.size < 12 then none else (decodeOptKey d 12).map (.programData (loadLE d 4 8))
    | _ => none

end LoaderState
end Svm
