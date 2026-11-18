import Svm.Examples.PToken.OwnerTransfer

/-! Wire-level facts for a repeated source/destination slot. The second
argument is an eight-byte reference to the first, followed by a fresh
authority record. No supply or mint comparison is required for this path. -/
namespace Svm.Examples.PToken
open FlatTransfer

structure SelfTransfer (t : TxnCtx) (instr : InstrInfo) where
  source : ResolvedAccount t
  destination : ResolvedAccount t
  authority : ResolvedAccount t
  amount : U64
  accounts : instr.accounts = #[source.arg, destination.arg, authority.arg]
  program : t.programKey? instr = some Pubkey.tokenProgram
  keyLimit : t.keys.size ≤ 256
  instruction : instr.data = transferData amount
  same : source.arg.indexInTxn = destination.arg.indexInTxn
  fresh : source.arg.indexInTxn ≠ authority.arg.indexInTxn
  sourceSize : source.account.data.size = tokenAccountSize
  initialized : loadLE64 source.account.data 108 1 = 1
  owned : source.account.owner = Pubkey.tokenProgram
  ownerAt : BytesAt source.account.data 32 authority.key.bytes
  noDelegate : loadLE64 source.account.data 72 1 ≠ 1
  singleOwner : authority.account.data.size ≠ 355
  sourceLamports : source.account.lamports < 2^64
  authorityFits : AlignedOutput.AccountFits authority.account

namespace SelfPath

abbrev base : U64 := inputRegionStart
abbrev sourcePtr : U64 := base+8
abbrev authorityPtr : U64 := base+10520

/-- Aligned instruction trailer pointer computed by the generic entrypoint. -/
def trailer (len : U64) : U64 := (authorityPtr + len + 10343) &&& 0xfffffffffffffff8

structure Reads (p : Program) (mem : Memory) (len amount balance : U64) (owner : Pubkey) : Prop where
  countByte : mem.read? p.memCfg base 1 = some 3
  count : mem.read? p.memCfg base 8 = some 3
  sourceLen : mem.read? p.memCfg (base+88) 8 = some 165
  duplicate : mem.read? p.memCfg (base+10512) 1 = some 0
  authority : mem.read? p.memCfg authorityPtr 1 = some 255
  authorityLen : mem.read? p.memCfg (authorityPtr+80) 8 = some len
  instructionLen : mem.read? p.memCfg (trailer len) 8 = some 9
  tag : mem.read? p.memCfg (trailer len+8) 1 = some 3
  amountAt : mem.read? p.memCfg (trailer len+9) 8 = some amount
  state : mem.read? p.memCfg (sourcePtr+196) 1 = some 1
  balanceAt : mem.read? p.memCfg (sourcePtr+152) 8 = some balance
  delegate : ∃ flag, mem.read? p.memCfg (sourcePtr+160) 1 = some flag ∧ flag ≠ 1
  authKey : mem.ReadSlice p.memCfg (authorityPtr+8) owner.bytes
  tokenOwner : mem.ReadSlice p.memCfg (sourcePtr+120) owner.bytes
  signed : mem.read? p.memCfg (authorityPtr+1) 1 = some 1
  programOwner : mem.ReadSlice p.memCfg (sourcePtr+40) Pubkey.tokenProgram.bytes

private theorem trailer_eq (n : Nat) (cap : n ≤ maxPermittedDataLength) :
    trailer (UInt64.ofNat n) = base + UInt64.ofNat (20856 + Serialize.alignUp n 8) := by
  let b : Nat := base.toNat + 20856
  have word : authorityPtr + UInt64.ofNat n + 10343 = UInt64.ofNat (b+n) + 7 := by
    rw [UInt64.ofNat_add]
    change (17179879704 : U64) + UInt64.ofNat n + 10343 = 17179890040 + UInt64.ofNat n + 7
    rw [UInt64.add_comm 17179879704 (UInt64.ofNat n), UInt64.add_comm 17179890040 (UInt64.ofNat n),
      UInt64.add_assoc, UInt64.add_assoc]
    rfl
  have bound : b+n+7 < 2^64 := by
    change n ≤ 10485760 at cap
    change 17179890040+n+7 < 2^64
    omega
  have aligned : Serialize.alignUp (b+n) 8 = base.toNat + (20856 + Serialize.alignUp n 8) := by
    change (17179890040+n+8-1)/8*8 = 17179869184+(20856+(n+8-1)/8*8)
    omega
  rw [trailer, word, AlignedInput.word_align8 _ bound, aligned, UInt64.ofNat_add, UInt64.ofNat_toNat]

end SelfPath
namespace SelfTransfer
variable {t : TxnCtx} {instr : InstrInfo} (call : SelfTransfer t instr)

abbrev length := UInt64.ofNat call.authority.account.data.size
abbrev balance := readU64LE call.source.account.data amountOffset

theorem reads {sr : Serialized} (layout : AlignedInput.CallLayout sr instr call.source call.destination call.authority)
    (p : Program) (mem : Memory) (flat : mem.input = FlatInput.regions sr.buffer) (signed : call.authority.arg.isSigner = true) :
    SelfPath.Reads p mem call.length call.amount call.balance call.authority.key := by
  let n := call.authority.account.data.size
  let pad := Serialize.alignUp n 8
  have fresh : call.destination.arg.indexInTxn ≠ call.authority.arg.indexInTxn := call.same ▸ call.fresh
  have sEnd : AlignedInput.nextRecord 8 call.source.account.data.size = 10512 := by rw [call.sourceSize]; decide
  have pair : AlignedInput.afterPair call.source call.destination = 10520 := by
    rw [AlignedInput.afterPair, ite_eq_left call.same, sEnd]
  have trailer : AlignedInput.instructionStart call.source call.destination call.authority = 20856+pad := by
    simp only [AlignedInput.instructionStart, AlignedInput.authorityRef, ite_eq_right call.fresh, ite_eq_right fresh,
      Option.isSome_none, Bool.false_eq_true, ite_false, pair, AlignedInput.nextRecord_eq]
    rfl
  obtain ⟨auth, _⟩ := layout.authority call.fresh fresh
  have marker := layout.authorityFresh call.fresh fresh
  rw [pair] at auth marker
  have aliased := (layout.alias call.same).2
  rw [sEnd] at aliased
  have ilen := layout.instructionLength
  have idata := layout.instructionData
  rw [trailer] at ilen idata
  obtain ⟨len9, tag3, amount⟩ := transfer_fields call.amount
  rw [← call.instruction] at len9 tag3 amount
  rw [len9] at ilen
  have cap : n ≤ maxPermittedDataLength := call.authorityFits.2
  have pBound : pad < 2^32-32000 := by
    simp only [pad, Serialize.alignUp, maxPermittedDataLength] at cap ⊢
    omega
  have bounds : 20856+pad+8+9 ≤ sr.buffer.size := len9 ▸ idata.fits
  have raw {off width : Nat} {v : U64} (address : off < 2^32) (room : off+width ≤ sr.buffer.size)
      (value : loadLE64 sr.buffer off width = v) :
      mem.read? p.memCfg (inputRegionStart + UInt64.ofNat off) width = some v :=
    (FlatInput.read? flat _ _ _ address room).trans (congrArg some value)
  have sl := layout.source.lengthWord
  rw [call.sourceSize] at sl
  have actual := SelfPath.trailer_eq n cap
  have rel (k : Nat) : SelfPath.trailer call.length + UInt64.ofNat k =
      inputRegionStart + UInt64.ofNat (20856+pad+k) := by rw [actual, UInt64.add_assoc, ← UInt64.ofNat_add]
  refine ⟨raw (off := 0) (by decide) (by omega) layout.count,
    raw (off := 0) (by decide) (by omega) layout.countWord,
    raw (off := 88) (by decide) (by omega) (AlignedInput.read_word64 sl (by decide)),
    raw (off := 10512) (by decide) (by omega) ((aliased.loadLE64_eq 0 1 (by decide)).trans (by decide)),
    raw (off := 10520) (by decide) (by omega) marker.marker,
    raw (off := 10600) (by decide) (by omega) (AlignedInput.read_word64 auth.lengthWord (by unfold maxPermittedDataLength at cap; omega)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [actual]
    exact raw (by omega) (by omega) (AlignedInput.read_word64 ilen (by decide))
  · change mem.read? p.memCfg (SelfPath.trailer call.length + UInt64.ofNat 8) 1 = _
    rw [rel 8]
    exact (FlatInput.read_slice flat _ idata 0 1 (by omega) (by rw [len9]; decide)).trans (congrArg some tag3)
  · change mem.read? p.memCfg (SelfPath.trailer call.length + UInt64.ofNat 9) 8 = _
    rw [rel 9]
    exact (FlatInput.read_slice flat _ idata 1 8 (by omega) (by rw [len9]; decide)).trans (congrArg some amount)
  · exact (FlatInput.read_slice flat _ layout.source.data 108 1 (by decide) (by rw [call.sourceSize]; decide)).trans
      (congrArg some call.initialized)
  · exact FlatInput.read_slice flat _ layout.source.data amountOffset 8 (by decide) (by rw [call.sourceSize]; decide)
  · exact ⟨_, FlatInput.read_slice flat _ layout.source.data 72 1 (by decide) (by rw [call.sourceSize]; decide), call.noDelegate⟩
  · change mem.ReadSlice p.memCfg (inputRegionStart + UInt64.ofNat (10520+8)) _
    exact FlatInput.reads_slice flat _ auth.keyBytes (by rw [call.authority.key.size_eq]; decide)
  · change mem.ReadSlice p.memCfg (inputRegionStart + UInt64.ofNat (8+88+32)) _
    exact FlatInput.reads_slice flat _ (layout.source.data.nested call.ownerAt) (by rw [call.authority.key.size_eq]; decide)
  · exact raw (off := 10521) (by decide) (by omega) (by simpa [signed] using marker.signer)
  · have owner := layout.source.ownerBytes
    rw [call.owned] at owner
    change mem.ReadSlice p.memCfg (inputRegionStart + UInt64.ofNat (8+40)) _
    exact FlatInput.reads_slice flat _ owner (by decide)

end SelfTransfer
end Svm.Examples.PToken
