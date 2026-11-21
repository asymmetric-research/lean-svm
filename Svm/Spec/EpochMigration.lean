import Svm.Spec.SlotBank

namespace Svm.Epoch

/-- Apply one of the pinned core-BPF migrations. An ineligible target or
buffer is a no-op. Stateless migrations check the verified build hash;
the loader-v2 replacement also runs the ELF deployment checks. -/
def migrate (b : SlotBank) (program buffer : Pubkey) (digest : Nat) (fromV2 : Bool) : SlotBank := Id.run do
  let src := b.get buffer
  if src.owner != Pubkey.bpfLoaderUpgradeable || src.data.size < 37 then return b
  let some (.buffer _) := LoaderState.decode src.data | return b
  let a := b.get program
  if fromV2 then
    if !a.executable || a.owner != Pubkey.bpfLoader then return b
  else if a.lamports != 0 then return b
  let loader := Pubkey.bpfLoaderUpgradeable
  let some pd := (LoaderV3.programDataAddress loader program).bind Pubkey.ofBytes? | return b
  let da := b.get pd
  -- SIMD-0444: a prefunded system-owned ProgramData destination need not be absent.
  if da.lamports != 0 && (!(fromV2 || b.features.active .relax_programdata_account_check_migration) ||
      da.owner != Pubkey.systemProgram) then return b
  let elf := src.data.extract 37 src.data.size
  let endPos := elf.data.foldl (fun (p : Nat × Nat) x => (p.1+1, if x != 0 then p.1+1 else p.2)) (0,0)
  let hash := (Crypto.Sha256.hash (elf.extract 0 endPos.2)).foldl (fun n x => n*256+x.toNat) 0
  -- SIMD-0690: the pinned Firedancer feature map assumes hash validation
  -- for these migrations based on gate ordering; this check is unconditional.
  if hash != digest || (fromV2 && !deployable b.features elf false) then return b
  let d := SlotBank.le 4 3 ++ SlotBank.le 8 b.slot ++ SlotBank.zeros 33 ++ elf
  if a.lamports+src.lamports+da.lamports ≥ 2^64 || b.rentExempt 36+b.rentExempt d.size ≥ 2^64 then return b
  let b := b.putTracked program ⟨b.rentExempt 36, SlotBank.le 4 2 ++ pd.bytes, loader, true⟩
  let b := b.putTracked pd ⟨b.rentExempt d.size, d, loader, false⟩
  return b.putTracked buffer emptyAccount

end Svm.Epoch
