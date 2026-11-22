import Svm.Spec.Codec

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

open Bincode Codec in
/-- bincode `UpgradeableLoaderState`. -/
def codec : Codec LoaderState := variants u32 [
  ⟨0, unit, fun () => .uninitialized, fun | .uninitialized => some () | _ => none⟩,
  ⟨1, option key, .buffer, fun | .buffer authority => some authority | _ => none⟩,
  ⟨2, key, .program, fun | .program dataKey => some dataKey | _ => none⟩,
  ⟨3, u64.prod (option key), fun (slot, authority) => .programData slot authority,
    fun | .programData slot authority => some (slot, authority) | _ => none⟩]

/-- Firedancer `fd_bpf_state_decode`; trailing bytes are ignored. -/
def decode (d : ByteArray) : Option LoaderState := codec.decode d

/-- Firedancer `fd_bpf_state_encode`. -/
def encode (s : LoaderState) : ByteArray := codec.enc s

end LoaderState
end Svm
