import Svm.Spec.SlotBank

namespace Svm.Epoch

/-- Build digests exclude the buffer's trailing padding; deployment copies it. -/
private def trimTrailingZeros (bytes : ByteArray) : ByteArray := Id.run do
  for distance in [:bytes.size] do
    let stop := bytes.size - distance
    if bytes.get! (stop - 1) != 0 then return bytes.extract 0 stop
  return .empty

/-- Apply one of the pinned core-BPF migrations. An ineligible target or
buffer is a no-op. Stateless migrations check the verified build hash;
the loader-v2 replacement also runs the ELF deployment checks. -/
def migrate (bank : SlotBank) (program buffer : Pubkey) (digest : Nat) (fromV2 : Bool) : SlotBank := Id.run do
  let source := bank.get buffer
  let loader := Pubkey.bpfLoaderUpgradeable
  if source.owner != loader || source.data.size < LoaderV3.bufferMetadataSize then return bank
  let some (.buffer _) := LoaderState.decode source.data | return bank
  let target := bank.get program
  if fromV2 then
    if !target.executable || target.owner != Pubkey.bpfLoader then return bank
  else if target.lamports != 0 then return bank

  let some programDataKey := (LoaderV3.programDataAddress loader program).bind Pubkey.ofBytes? | return bank
  let programData := bank.get programDataKey
  -- SIMD-0444: a prefunded system-owned ProgramData destination need not be absent.
  let allowPrefund := fromV2 || bank.features.active .relax_programdata_account_check_migration
  if programData.lamports != 0 && (!allowPrefund || programData.owner != Pubkey.systemProgram) then return bank

  let elf := source.data.extract LoaderV3.bufferMetadataSize source.data.size
  let hash := (Crypto.Sha256.hash (trimTrailingZeros elf)).foldl (fun acc byte => acc * 256 + byte.toNat) 0
  -- SIMD-0690: the pinned Firedancer feature map assumes hash validation
  -- for these migrations based on gate ordering; this check is unconditional.
  if hash != digest || (fromV2 && !deployable bank.features elf false) then return bank

  -- A missing authority encodes as one byte, but the ELF starts after the
  -- full fixed-width ProgramData metadata area.
  let header := LoaderV3.encodeState (.programData bank.slot none)
  let image := header ++ SlotBank.zeros (programdataMetadataSize - header.size) ++ elf
  let programRent := bank.rentExempt LoaderV3.sizeOfProgram
  let dataRent := bank.rentExempt image.size
  if target.lamports + source.lamports + programData.lamports > u64Max || programRent + dataRent > u64Max then
    return bank
  let bank := bank.putTracked program ⟨programRent, LoaderV3.encodeState (.program programDataKey), loader, true⟩
  let bank := bank.putTracked programDataKey ⟨dataRent, image, loader, false⟩
  return bank.putTracked buffer emptyAccount

end Svm.Epoch
