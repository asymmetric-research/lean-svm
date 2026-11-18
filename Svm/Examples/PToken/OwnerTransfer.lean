import Svm.Proof.Bpf
import Svm.Examples.PToken.OwnerPath
import Svm.Examples.PToken.TransferWriteback

/-! The ordinary tag-3 transfer with three distinct transaction accounts
and a single owner authority. The requested amount is part of the wire data. -/
namespace Svm.Examples.PToken
open FlatTransfer

def transferData (amount : U64) : ByteArray := ⟨#[3]⟩ ++ Serialize.u64le amount.toNat

private theorem transfer_fields (amount : U64) :
    (transferData amount).size = 9 ∧ loadLE64 (transferData amount) 0 1 = 3 ∧
    loadLE64 (transferData amount) 1 8 = amount := by
  let tag : ByteArray := ⟨#[3]⟩
  have head : BytesAt (transferData amount) 0 tag := by
    simpa only [ByteArray.empty_append, ByteArray.size_empty, tag, transferData] using
      BytesAt.middle ByteArray.empty tag (Serialize.u64le amount.toNat)
  have body : BytesAt (transferData amount) 1 (Serialize.u64le amount.toNat) := by
    simpa only [show tag.size = 1 by decide, ByteArray.append_empty, tag, transferData] using BytesAt.middle tag (Serialize.u64le amount.toNat) ByteArray.empty
  exact ⟨by simp [transferData, Serialize.u64le]; rfl, (head.loadLE64_eq 0 1 (by decide)).trans (by decide),
    (AlignedInput.read_word64 body amount.toNat_lt).trans UInt64.ofNat_toNat⟩

structure TokenFields {t : TxnCtx} (arg : ResolvedAccount t) (mint program : Pubkey) : Prop where
  length : arg.account.data.size = tokenAccountSize
  initialized : loadLE64 arg.account.data 108 1 = 1
  mintAt : BytesAt arg.account.data 0 mint.bytes
  writable : arg.arg.isWritable = true
  owned : arg.account.owner = program
  lamports : arg.account.lamports < 2^64

/-- Transaction-level hypotheses for the single-owner, non-native branch.
Signer privilege and sufficient funds are checked separately along the VM path. -/
structure OwnerTransfer (t : TxnCtx) (instr : InstrInfo) where
  source : ResolvedAccount t
  destination : ResolvedAccount t
  authority : ResolvedAccount t
  program : Pubkey
  mint : Pubkey
  amount : U64
  accounts : instr.accounts = #[source.arg, destination.arg, authority.arg]
  programKey : t.programKey? instr = some program
  keyLimit : t.keys.size ≤ 256
  instruction : instr.data = transferData amount
  distinct : source.key ≠ destination.key
  sourceFresh : source.arg.indexInTxn ≠ authority.arg.indexInTxn
  destFresh : destination.arg.indexInTxn ≠ authority.arg.indexInTxn
  sourceToken : TokenFields source mint program
  destToken : TokenFields destination mint program
  ownerAt : BytesAt source.account.data 32 authority.key.bytes
  noDelegate : loadLE64 source.account.data 72 1 = 0
  nonNative : loadLE source.account.data 109 1 = 0
  singleOwner : authority.account.data.size ≠ 355
  authorityFits : AlignedOutput.AccountFits authority.account

namespace OwnerTransfer
variable {t : TxnCtx} {instr : InstrInfo} (call : OwnerTransfer t instr)

abbrev sourceBalance := readU64LE call.source.account.data amountOffset
abbrev destBalance := readU64LE call.destination.account.data amountOffset
abbrev authorityLength := UInt64.ofNat call.authority.account.data.size

/-- The same transfer call in a context that agrees on all its arguments. -/
def transport {t' : TxnCtx} (view : t.AgreesOn t' instr) : OwnerTransfer t' instr :=
  let s := call.source.transport view (by simp [call.accounts])
  let d := call.destination.transport view (by simp [call.accounts])
  let a := call.authority.transport view (by simp [call.accounts])
  { source := s, destination := d, authority := a, program := call.program, mint := call.mint, amount := call.amount
    accounts := call.accounts, programKey := by simpa only [TxnCtx.programKey?, view.keys] using call.programKey
    keyLimit := view.keys ▸ call.keyLimit, instruction := call.instruction
    distinct := call.distinct, sourceFresh := call.sourceFresh, destFresh := call.destFresh
    sourceToken := ⟨call.sourceToken.length, call.sourceToken.initialized, call.sourceToken.mintAt,
      call.sourceToken.writable, call.sourceToken.owned, call.sourceToken.lamports⟩
    destToken := ⟨call.destToken.length, call.destToken.initialized, call.destToken.mintAt,
      call.destToken.writable, call.destToken.owned, call.destToken.lamports⟩
    ownerAt := call.ownerAt, noDelegate := call.noDelegate, nonNative := call.nonNative
    singleOwner := call.singleOwner, authorityFits := call.authorityFits }

theorem reads {sr : Serialized} (layout : AlignedInput.CallLayout sr instr call.source call.destination call.authority)
    (p : Program) (mem : Memory) (flat : mem.input = FlatInput.regions sr.buffer) :
    let x : OwnerPath.Input := ⟨mem, inputRegionStart, []⟩
    OwnerPath.HeaderReads p x ∧ OwnerPath.RequestReads p x call.authorityLength call.amount ∧
    OwnerPath.AccountReads p x call.sourceBalance call.mint call.authority.key ∧
    x.read p 21017 1 = some (if call.authority.arg.isSigner then 1 else 0) := by
  let n := call.authority.account.data.size
  let pad := Serialize.alignUp n 8
  have sd := call.source.index_ne_of_key_ne call.destination call.distinct
  have ds : AlignedInput.nextRecord 8 call.source.account.data.size = 10512 := by rw [call.sourceToken.length]; decide
  have auth : AlignedInput.afterPair call.source call.destination = 21016 := by
    rw [AlignedInput.afterPair, ite_eq_right sd, ds, call.destToken.length]; decide
  have trailer : AlignedInput.instructionStart call.source call.destination call.authority = 31352+pad := by
    simp only [AlignedInput.instructionStart, AlignedInput.authorityRef, ite_eq_right call.sourceFresh,
      ite_eq_right call.destFresh, Option.isSome_none, Bool.false_eq_true, ite_false, auth, AlignedInput.nextRecord_eq]
    rfl
  have d := layout.destination
  rw [ite_eq_right sd, ds] at d
  obtain ⟨a, _⟩ := layout.authority call.sourceFresh call.destFresh
  rw [auth] at a
  have df := layout.destFresh sd
  have af := layout.authorityFresh call.sourceFresh call.destFresh
  rw [ds] at df
  rw [auth] at af
  have ilen := layout.instructionLength
  have idata := layout.instructionData
  rw [trailer] at ilen idata
  obtain ⟨len9, tag3, amt⟩ := transfer_fields call.amount
  rw [← call.instruction] at len9 tag3 amt
  have cap : n ≤ maxPermittedDataLength := call.authorityFits.2
  have padBound : pad < 2^32 - 32000 := by
    simp only [pad, Serialize.alignUp, maxPermittedDataLength] at cap ⊢
    omega
  have aligned : OwnerPath.padded call.authorityLength = UInt64.ofNat pad :=
    AlignedInput.word_align8 n (by unfold maxPermittedDataLength at cap; omega)
  have room : 31352+pad+8+9 ≤ sr.buffer.size := len9 ▸ idata.fits
  have read := FlatInput.read? flat p.memCfg
  have raw {off len : Nat} {value : U64} (address : off < 2^32) (bounds : off+len ≤ sr.buffer.size)
      (val : loadLE64 sr.buffer off len = value) :
      mem.read? p.memCfg (inputRegionStart + UInt64.ofNat off) len = some value :=
    (read off len address bounds).trans (congrArg some val)
  have sData := layout.source.data
  have sLen := layout.source.lengthWord
  have dLen := d.lengthWord
  rw [call.sourceToken.length] at sLen
  rw [call.destToken.length] at dLen
  have aFits64 : n < 2^64 := by unfold maxPermittedDataLength at cap; omega
  have dyn (off : Nat) : inputRegionStart + OwnerPath.padded call.authorityLength + UInt64.ofNat off =
      inputRegionStart + UInt64.ofNat (off+pad) := by rw [aligned, UInt64.add_assoc, ← UInt64.ofNat_add, Nat.add_comm pad]
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [show UInt64.ofNat 0 = 0 by rfl, UInt64.add_zero] using raw (off := 0) (by decide) (by omega) layout.count
  · exact raw (off := 88) (by decide) (by omega) (AlignedInput.read_word64 sLen (by decide))
  · exact raw (off := 10512) (by decide) (by omega) df.marker
  · exact raw (off := 10592) (by decide) (by omega) (AlignedInput.read_word64 dLen (by decide))
  · exact raw (off := 21016) (by decide) (by omega) af.marker
  · exact raw (off := 21096) (by decide) (by omega) (AlignedInput.read_word64 a.lengthWord aFits64)
  · change mem.read? p.memCfg (inputRegionStart + OwnerPath.padded call.authorityLength + UInt64.ofNat 31352) 8 = _
    rw [dyn 31352]
    rw [len9] at ilen
    exact raw (by omega) (by omega) (AlignedInput.read_word64 ilen (by decide))
  · change mem.read? p.memCfg (inputRegionStart + OwnerPath.padded call.authorityLength + UInt64.ofNat 31360) 1 = _
    rw [dyn 31360, show 31360+pad = 31352+pad+8+0 by omega]
    exact (FlatInput.read_slice flat p.memCfg idata 0 1 (by omega) (by rw [len9]; decide)).trans (congrArg some tag3)
  · change mem.read? p.memCfg (inputRegionStart + OwnerPath.padded call.authorityLength + UInt64.ofNat 31361) 8 = _
    rw [dyn 31361, show 31361+pad = 31352+pad+8+1 by omega]
    exact (FlatInput.read_slice flat p.memCfg idata 1 8 (by omega) (by rw [len9]; decide)).trans (congrArg some amt)
  · exact (FlatInput.read_slice flat p.memCfg sData 108 1 (by decide) (by rw [call.sourceToken.length]; decide)).trans
      (congrArg some call.sourceToken.initialized)
  · exact (FlatInput.read_slice flat p.memCfg d.data 108 1 (by decide) (by rw [call.destToken.length]; decide)).trans
      (congrArg some call.destToken.initialized)
  · exact FlatInput.read_slice flat p.memCfg sData 64 8 (by decide) (by rw [call.sourceToken.length]; decide)
  · exact FlatInput.reads_slice flat p.memCfg (sData.nested call.sourceToken.mintAt) (by rw [call.mint.size_eq]; decide)
  · exact FlatInput.reads_slice flat p.memCfg (d.data.nested call.destToken.mintAt) (by rw [call.mint.size_eq]; decide)
  · exact (FlatInput.read_slice flat p.memCfg sData 72 1 (by decide) (by rw [call.sourceToken.length]; decide)).trans
      (congrArg some call.noDelegate)
  · exact FlatInput.reads_slice flat p.memCfg (sData.nested call.ownerAt) (by rw [call.authority.key.size_eq]; decide)
  · exact FlatInput.reads_slice flat p.memCfg a.keyBytes (by rw [call.authority.key.size_eq]; decide)
  · exact raw (off := 21017) (by decide) (by omega) af.signer

theorem length_ne_multisig : call.authorityLength ≠ 355 := by
  intro eq
  apply call.singleOwner
  have bound := call.authorityFits.2
  have small : call.authority.account.data.size < 2^64 := by unfold maxPermittedDataLength at bound; omega
  simpa only [authorityLength, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small, show (355 : U64).toNat = 355 by decide] using congrArg UInt64.toNat eq

/-- Insufficient funds and a missing owner signature both send the real
entrypoint to their respective error handlers with the initial memory.
The statement stops where the handler begins. -/
theorem rejection_guards (p : Program) (code : OwnerCode.Matches p) (cu : Nat) (r2 : U64) :
    ∃ sr, serializeParameters AlignedInput.flatCfg t instr false = .ok sr ∧
      ∀ (mem : Memory), mem.input = sr.inputRegions t instr →
        let x : OwnerPath.Input := ⟨mem, inputRegionStart, []⟩
        let start := (p.initState cu mem r2).toMachine
        (call.sourceBalance < call.amount → RunsTo p 36 start (x.At 5078)) ∧
        (call.amount ≤ call.sourceBalance → call.authority.arg.isSigner = false → RunsTo p 66 start (x.At 6159)) := by
  obtain ⟨sr, ok, layout⟩ := AlignedInput.serialize_call instr call.source call.destination call.authority
    call.accounts call.keyLimit call.programKey
  refine ⟨sr, ok, ?_⟩
  intro mem input
  let x : OwnerPath.Input := ⟨mem, inputRegionStart, []⟩
  have entry : x.At 225 (p.initState cu mem r2).toMachine :=
    OwnerPath.Input.at_entry code mem _ r2
  obtain ⟨headers, request, acs, signer⟩ := call.reads layout p mem
    (input.trans (FlatInput.inputRegions layout.regions t instr))
  constructor
  · intro short
    exact (OwnerPath.to_funds code entry headers request acs).bind fun _ h =>
      OwnerPath.insufficient_funds code h request acs short
  · intro enough unsigned
    rw [unsigned] at signer
    exact (OwnerPath.to_signature code entry headers request acs enough call.length_ne_multisig).bind fun _ h =>
      OwnerPath.missing_signature code h signer

/-- The final account table and the copied-back buffer observe the same debit
and credit. All sums are mathematical natural numbers. -/
structure Effect (sr : Serialized) (out : ByteArray) (final : TxnCtx) (delta : Int := t.resizeDelta) : Prop where
  accounts : Posted call.source call.destination out final delta
  bytes : FieldsUpdated sr.buffer out call.amount
  balances : ∃ src dst, final.accounts[call.source.arg.indexInTxn]? = some src ∧
    final.accounts[call.destination.arg.indexInTxn]? = some dst ∧
    let balance := fun (acc : Account) => (readU64LE acc.data amountOffset).toNat
    balance src + call.amount.toNat = call.sourceBalance.toNat ∧
    balance dst = call.destBalance.toNat + call.amount.toNat ∧
    balance src + balance dst = call.sourceBalance.toNat + call.destBalance.toNat

/-- All 76 instructions from VM initialization through a successful return
and account writeback, for a positive ordinary single-owner transfer. -/
theorem entrypoint {sr : Serialized}
    (serialized : serializeParameters AlignedInput.flatCfg t instr false = .ok sr)
    {p : Program} (code : OwnerCode.Matches p) (cu : Nat) (r2 : U64) (mem : Memory)
    (input : mem.input = sr.inputRegions t instr) (budget : mem.resizeDelta ≤ maxAccountDataAllocsPerTxn)
    (signed : call.authority.arg.isSigner = true) (positive : call.amount ≠ 0)
    (enough : call.amount ≤ call.sourceBalance) {supply : U64} {rest : Nat}
    (inv : SupplyInvariant call.sourceBalance call.destBalance supply rest) :
    ∃ last final, ExitsIn p 76 (p.initState cu mem r2).toMachine last ∧ last.getReg 0 = 0 ∧
      let out := sr.bufferAfter last.mem.input
      deserializeParameters AlignedInput.flatCfg (pullAccounts sr.regions instr t last.mem)
        instr false sr.preLens out = (.ok (), final) ∧ call.Effect sr out final mem.resizeDelta := by
  obtain ⟨sr', ok, layout⟩ := AlignedInput.serialize_call instr call.source call.destination call.authority
    call.accounts call.keyLimit call.programKey
  have eq := Except.ok.inj (ok.symm.trans serialized)
  subst sr'
  let x : OwnerPath.Input := ⟨mem, inputRegionStart, []⟩
  have entry : x.At 225 (p.initState cu mem r2).toMachine :=
    OwnerPath.Input.at_entry code mem _ r2
  obtain ⟨headers, request, accounts, signer⟩ := call.reads layout p mem
    (input.trans (FlatInput.inputRegions layout.regions t instr))
  rw [signed] at signer
  obtain ⟨mid, path, ready⟩ := OwnerPath.to_stores code entry headers request accounts signer enough positive call.length_ne_multisig
  obtain ⟨⟨pc, base, memEq, frames⟩, amount, balance⟩ := ready
  change mid.mem = mem at memEq
  obtain ⟨last, final, done, status, wrote, posted, bytes, money⟩ := resolved_writeback instr
    call.source call.destination call.authority call.accounts call.keyLimit call.programKey serialized
    call.distinct call.sourceToken.length call.destToken.length call.nonNative
    call.sourceToken.writable call.sourceToken.owned call.destToken.writable call.destToken.owned
    call.sourceToken.lamports call.destToken.lamports call.authorityFits.1 call.authorityFits.2
    p mid code.transfer code.returnCode pc frames base (memEq ▸ input)
    (memEq ▸ budget) balance supply rest inv (amount ▸ enough)
  rw [memEq] at posted
  rw [amount] at bytes money
  exact ⟨last, final, path.then_exit done, status, wrote, posted, bytes, money⟩

/-- The runtime instruction outcome for a positive tag-3 owner transfer.
The VM's 76 CUs are charged in addition to the runtime's heap setup cost. -/
theorem execute (invoke : Invoker) (env : ExecEnv) (rp : ReadyProgram) (cu : Nat)
    (flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg)
    (code : OwnerCode.Matches rp.program) (heap : env.heapSize ≤ heapMax)
    (fuel : heapCost env.heapSize + 76 ≤ cu) (budget : t.resizeDelta ≤ maxAccountDataAllocsPerTxn)
    (signed : call.authority.arg.isSigner = true) (positive : call.amount ≠ 0)
    (enough : call.amount ≤ call.sourceBalance) {supply : U64} {rest : Nat}
    (inv : SupplyInvariant call.sourceBalance call.destBalance supply rest) :
    let result := bpfExecute invoke env t instr cu rp false
    result.result = .ok () ∧ result.cu = cu-heapCost env.heapSize-76 ∧ result.unmodelled = none ∧
      ∃ sr out, serializeParameters AlignedInput.flatCfg t instr false = .ok sr ∧ call.Effect sr out result.txn := by
  obtain ⟨sr, ok, _⟩ := AlignedInput.serialize_three instr call.source call.destination call.authority
    call.accounts call.keyLimit call.programKey
  apply bpfExecute_of_exits invoke env t instr rp false cu 76 (flat ▸ ok) heap fuel
    (fun result => result.result = .ok () ∧ result.cu = _ ∧ result.unmodelled = none ∧
      ∃ sr out, serializeParameters AlignedInput.flatCfg t instr false = .ok sr ∧ call.Effect sr out result.txn)
  intro mem r2 input delta
  obtain ⟨last, final, exit, zero, wrote, effect⟩ := call.entrypoint ok code _ r2 mem input
    (delta ▸ budget) signed positive enough inv
  rw [delta] at effect
  refine ⟨last, exit, ?_⟩
  rw [flat, bpfReturn_ok _ zero wrote]
  exact ⟨rfl, rfl, rfl, sr, _, ok, effect⟩

end OwnerTransfer
end Svm.Examples.PToken
