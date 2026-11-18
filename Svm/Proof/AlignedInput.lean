import Svm.Proof.FlatInput
import Svm.Proof.AccountRefs

/-! Layout of three accounts in the aligned, contiguous ABI.
An instruction position selects a transaction slot. A repeated slot shares
the first position's metadata and consumes only a duplicate marker. -/
namespace Svm.AlignedInput

def flatCfg : SerializeCfg := ⟨false, false, false⟩

/-- Start of the record following a fresh aligned account. -/
def nextRecord (start dataLen : Nat) : Nat :=
  start + 88 + dataLen + (maxPermittedDataIncrease +
    (Serialize.alignUp dataLen bpfAlignOfU128 - dataLen)) + 8

/-- The loader reserves the payload rounded to eight bytes, independently of its contents. -/
theorem nextRecord_eq (start n : Nat) :
    nextRecord start n = start + 10336 + Serialize.alignUp n 8 := by
  simp only [nextRecord, maxPermittedDataIncrease, bpfAlignOfU128, Serialize.alignUp]
  omega

/-- The align-up instruction idiom agrees with the loader's natural-number alignment. -/
theorem word_align8 (n : Nat) (bound : n+7 < 2^64) :
    (UInt64.ofNat n + 7) &&& 0xfffffffffffffff8 = UInt64.ofNat (Serialize.alignUp n 8) := by
  let x := n + 7
  let mask : Nat := 0xfffffffffffffff8
  have high : (x &&& mask) / 8 = x/8 := calc
    _ = (x / 8) &&& (mask / 8) := Nat.and_div_two_pow (n := 3)
    _ = (x / 8) &&& (2^61-1) := by rw [show mask / 8 = 2^61-1 by dsimp only [mask]]
    _ = _ := Nat.and_two_pow_sub_one_of_lt_two_pow (by dsimp [x]; omega)
  have low : (x &&& mask) % 8 = 0 := calc
    _ = (x % 8) &&& (mask % 8) := Nat.and_mod_two_pow (n := 3)
    _ = 0 := by rw [show mask % 8 = 0 by dsimp only [mask], Nat.and_zero]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2^64 by omega), Nat.mod_eq_of_lt bound, Serialize.alignUp]
  change x &&& mask = ((n+8-1)/8*8) % 2^64
  dsimp [x] at high low ⊢
  omega

/-- Byte ranges read by the loader for a fresh record. -/
structure RecordFields (buf : ByteArray) (start : Nat) (key : Pubkey) (account : Account) : Prop where
  keyBytes : BytesAt buf (start + 8) key.bytes
  data : BytesAt buf (start + 88) account.data
  lengthWord : BytesAt buf (start + 80) (Serialize.u64le account.data.size)
  ownerBytes : BytesAt buf (start + 40) account.owner.bytes
  lamportWord : BytesAt buf (start + 72) (Serialize.u64le account.lamports)

/-- The serialized account fields together with the VM addresses for one argument. -/
structure AccountAt {t : TxnCtx} (sr : Serialized) (pos start : Nat) (a : ResolvedAccount t) : Prop
    extends RecordFields sr.buffer start a.key a.account where
  keyAddr : sr.metas[pos]!.vmKeyAddr = inputRegionStart.toNat + (start + 8)
  dataAddr : sr.metas[pos]!.vmDataAddr = inputRegionStart.toNat + (start + 88)

def duplicate (first : Nat) : ByteArray := ⟨#[UInt8.ofNat first]⟩ ++ Serialize.zeros 7

/-- Start of the third physical record, including a possible duplicate marker. -/
def afterPair {t : TxnCtx} (s d : ResolvedAccount t) : Nat :=
  if s.arg.indexInTxn = d.arg.indexInTxn then nextRecord 8 s.account.data.size + 8
  else nextRecord (nextRecord 8 s.account.data.size) d.account.data.size

/-- The first earlier instruction position for the authority, if one exists. -/
def authorityRef {t : TxnCtx} (s d a : ResolvedAccount t) : Option Nat :=
  if s.arg.indexInTxn = a.arg.indexInTxn then some 0
  else if d.arg.indexInTxn = a.arg.indexInTxn then some 1 else none

structure ThreeLayout {t : TxnCtx} (sr : Serialized) (s d a : ResolvedAccount t) : Prop where
  regions : sr.regions = #[FlatInput.descriptor sr.buffer.size]
  source : AccountAt sr 0 8 s
  destination : AccountAt sr 1
    (if s.arg.indexInTxn = d.arg.indexInTxn then 8 else nextRecord 8 s.account.data.size) d
  alias : s.arg.indexInTxn = d.arg.indexInTxn →
    sr.metas[1]! = sr.metas[0]! ∧ BytesAt sr.buffer (nextRecord 8 s.account.data.size) (duplicate 0)
  preLen0 : sr.preLens[0]! = s.account.data.size
  preLen1 : s.arg.indexInTxn ≠ d.arg.indexInTxn → sr.preLens[1]! = d.account.data.size
  authority : s.arg.indexInTxn ≠ a.arg.indexInTxn → d.arg.indexInTxn ≠ a.arg.indexInTxn →
    RecordFields sr.buffer (afterPair s d) a.key a.account ∧ sr.preLens[2]! = a.account.data.size
  authorityAlias : ∀ i, authorityRef s d a = some i →
    sr.metas[2]! = sr.metas[i]! ∧ BytesAt sr.buffer (afterPair s d) (duplicate i)

private def flag (b : Bool) : ByteArray := ⟨#[if b then 1 else 0]⟩

private def flags (arg : InstrAccount) (acc : Account) : ByteArray :=
  (ByteArray.mk #[255]) ++ flag arg.isSigner ++ flag arg.isWritable ++ flag acc.executable ++ Serialize.zeros 4

private def header {t : TxnCtx} (a : ResolvedAccount t) : ByteArray :=
  flags a.arg a.account ++ a.key.bytes ++ a.account.owner.bytes ++
    Serialize.u64le a.account.lamports ++ Serialize.u64le a.account.data.size

private def padding (len : Nat) : ByteArray :=
  Serialize.zeros (maxPermittedDataIncrease + (Serialize.alignUp len bpfAlignOfU128 - len))

private def record {t : TxnCtx} (a : ResolvedAccount t) : ByteArray :=
  header a ++ a.account.data ++ padding a.account.data.size ++ Serialize.u64le (2^64 - 1)

private theorem mk_size (xs : Array UInt8) : (ByteArray.mk xs).size = xs.size := rfl
private theorem zeros_size (n : Nat) : (Serialize.zeros n).size = n := by simp [Serialize.zeros, mk_size]
private theorem word_size (n : Nat) : (Serialize.u64le n).size = 8 := by simp [Serialize.u64le, mk_size]
/-- Recover the natural number in an eight-byte ABI field when it fits in u64. -/
theorem read_word {buf : ByteArray} {off n : Nat} (h : BytesAt buf off (Serialize.u64le n))
    (fits : n < 2^64) : loadLE buf off 8 = n := by
  have read := h.loadLE_eq 0 8 (by simp only [word_size, Nat.zero_add, Nat.le_refl])
  rw [Nat.add_zero] at read
  exact read.trans (loadLE_storeLE_self _ 0 n 8 (by decide) fits)

theorem read_word64 {buf : ByteArray} {off n : Nat} (h : BytesAt buf off (Serialize.u64le n))
    (fits : n < 2^64) : loadLE64 buf off 8 = UInt64.ofNat n := by
  rw [loadLE64_eq_ofNat, read_word h fits]

/-- Parse a public key from a complete serialized field. -/
theorem read_key {buf : ByteArray} {off : Nat} {key : Pubkey} (h : BytesAt buf off key.bytes) :
    Pubkey.ofBytes? (buf.extract off (off+32)) = some key := by
  have bytes := h.extract
  rw [key.size_eq] at bytes
  simp [bytes, Pubkey.ofBytes?, key.size_eq]

private theorem flags_size (arg : InstrAccount) (acc : Account) : (flags arg acc).size = 8 := by
  simp [flags, flag, zeros_size, mk_size]
private theorem header_size {t : TxnCtx} (a : ResolvedAccount t) : (header a).size = 88 := by
  simp [header, flags_size, word_size, Pubkey.size_eq]
private theorem record_end {t : TxnCtx} (pre : ByteArray) (a : ResolvedAccount t) :
    (pre ++ record a).size = nextRecord pre.size a.account.data.size := by
  simp [record, header_size, padding, zeros_size, word_size, nextRecord, Nat.add_assoc]

private theorem recordBytes {t : TxnCtx} (a : ResolvedAccount t) :
    RecordFields (record a) 0 a.key a.account := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [record, header, ByteArray.append_assoc, flags_size] using
      BytesAt.middle (flags a.arg a.account) a.key.bytes (a.account.owner.bytes ++
        Serialize.u64le a.account.lamports ++ Serialize.u64le a.account.data.size ++
        a.account.data ++ padding a.account.data.size ++ Serialize.u64le (2^64 - 1))
  · simpa only [record, ByteArray.append_assoc, header_size] using
      BytesAt.middle (header a) a.account.data (padding a.account.data.size ++ Serialize.u64le (2^64 - 1))
  · let pre := flags a.arg a.account ++ a.key.bytes ++ a.account.owner.bytes ++ Serialize.u64le a.account.lamports
    have size : pre.size = 80 := by simp [pre, flags_size, word_size, Pubkey.size_eq]
    change BytesAt _ 80 _
    rw [← size]
    simpa only [record, header, pre, ByteArray.append_assoc] using
      BytesAt.middle pre (Serialize.u64le a.account.data.size)
        (a.account.data ++ padding a.account.data.size ++ Serialize.u64le (2^64 - 1))
  · let pre := flags a.arg a.account ++ a.key.bytes
    have size : pre.size = 40 := by simp [pre, flags_size, Pubkey.size_eq]
    change BytesAt _ 40 _
    rw [← size]
    simpa only [record, header, pre, ByteArray.append_assoc] using BytesAt.middle pre
      a.account.owner.bytes (Serialize.u64le a.account.lamports ++ Serialize.u64le a.account.data.size ++
        a.account.data ++ padding a.account.data.size ++ Serialize.u64le (2^64 - 1))
  · let pre := flags a.arg a.account ++ a.key.bytes ++ a.account.owner.bytes
    have size : pre.size = 72 := by simp [pre, flags_size, Pubkey.size_eq]
    change BytesAt _ 72 _
    rw [← size]
    simpa only [record, header, pre, ByteArray.append_assoc] using BytesAt.middle pre
      (Serialize.u64le a.account.lamports) (Serialize.u64le a.account.data.size ++
        a.account.data ++ padding a.account.data.size ++ Serialize.u64le (2^64 - 1))

private theorem loop3 {β : Type} (init : β) (f : Nat → β → Except InstrError (ForInStep β)) :
    forIn [0:3] init f = forIn [0, 1, 2] init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; rfl

private theorem seen_none (idx : Nat) (h : idx < 256) :
    (Array.replicate 256 (none : Option Nat))[idx]! = none := by simp [getElem!_pos, h]

private theorem write_flat (st : Serialize.St) (i : Nat) (bytes : ByteArray) (perm : Bool) :
    Serialize.writeAccount flatCfg st i bytes false perm =
      ((st.push bytes).push (padding bytes.size), none) := rfl

private def secondStart {t : TxnCtx} (s d : ResolvedAccount t) : Nat :=
  if s.arg.indexInTxn = d.arg.indexInTxn then 8 else nextRecord 8 s.account.data.size

private def thirdRef {t : TxnCtx} (s d a : ResolvedAccount t) : Option Nat :=
  let first := (Array.replicate 256 (none : Option Nat)).set! s.arg.indexInTxn (some 0)
  let table := if s.arg.indexInTxn = d.arg.indexInTxn then first else first.set! d.arg.indexInTxn (some 1)
  table[a.arg.indexInTxn]!

private theorem thirdRef_eq {t : TxnCtx} (s d a : ResolvedAccount t) (limit : t.keys.size ≤ 256) :
    thirdRef s d a = authorityRef s d a := by
  have si := s.index_lt limit
  have di := d.index_lt limit
  have ai := a.index_lt limit
  by_cases sd : s.arg.indexInTxn = d.arg.indexInTxn
  · simp only [thirdRef, ite_eq_left sd, authorityRef]
    by_cases sa : s.arg.indexInTxn = a.arg.indexInTxn
    · rw [ite_eq_left sa, ← sa, Array.getElem!_set!_self]
      simpa using si
    · have da := fun h => sa (sd.trans h)
      rw [ite_eq_right sa, ite_eq_right da, Array.getElem!_set!_ne _ _ _ _ sa, seen_none _ ai]
  · simp only [thirdRef, ite_eq_right sd, authorityRef]
    by_cases da : d.arg.indexInTxn = a.arg.indexInTxn
    · have sa : s.arg.indexInTxn ≠ a.arg.indexInTxn := fun h => sd (h.trans da.symm)
      rw [ite_eq_right sa, ite_eq_left da, ← da, Array.getElem!_set!_self]
      simpa using di
    · rw [Array.getElem!_set!_ne _ _ _ _ da]
      by_cases sa : s.arg.indexInTxn = a.arg.indexInTxn
      · rw [ite_eq_left sa, ← sa, Array.getElem!_set!_self]
        simpa using si
      · rw [ite_eq_right sa, ite_eq_right da, Array.getElem!_set!_ne _ _ _ _ sa, seen_none _ ai]

private theorem pair_end {t : TxnCtx} (s d : ResolvedAccount t) :
    (Serialize.u64le 3 ++ record s ++
      (if s.arg.indexInTxn = d.arg.indexInTxn then duplicate 0 else record d)).size = afterPair s d := by
  by_cases sd : s.arg.indexInTxn = d.arg.indexInTxn
  · rw [ite_eq_left sd, afterPair, ite_eq_left sd, ByteArray.size_append, record_end, word_size]
    rfl
  · simp only [ite_eq_right sd, afterPair, record_end, word_size]

private def thirdBytes {t : TxnCtx} (s d a : ResolvedAccount t) : ByteArray :=
  (thirdRef s d a).elim (record a) duplicate

private def trailer (instr : InstrInfo) (program : Pubkey) : ByteArray :=
  Serialize.u64le instr.data.size ++ instr.data ++ program.bytes

private structure Prefix {t : TxnCtx} (sr : Serialized) (s d a : ResolvedAccount t) (tail : ByteArray) : Prop where
  flat : sr.regions = #[FlatInput.descriptor sr.buffer.size]
  bytes : sr.buffer = Serialize.u64le 3 ++ record s ++
    (if s.arg.indexInTxn = d.arg.indexInTxn then duplicate 0 else record d) ++ thirdBytes s d a ++ tail
  key0 : sr.metas[0]!.vmKeyAddr = inputRegionStart.toNat + (8 + 8)
  data0 : sr.metas[0]!.vmDataAddr = inputRegionStart.toNat + (8 + 88)
  key1 : sr.metas[1]!.vmKeyAddr = inputRegionStart.toNat + (secondStart s d + 8)
  data1 : sr.metas[1]!.vmDataAddr = inputRegionStart.toNat + (secondStart s d + 88)
  shared : s.arg.indexInTxn = d.arg.indexInTxn → sr.metas[1]! = sr.metas[0]!
  pre0 : sr.preLens[0]! = s.account.data.size
  pre1 : s.arg.indexInTxn ≠ d.arg.indexInTxn → sr.preLens[1]! = d.account.data.size
  shared2 : ∀ i, i < 2 → thirdRef s d a = some i → sr.metas[2]! = sr.metas[i]!
  pre2 : sr.preLens[2]! = (thirdRef s d a).elim a.account.data.size (fun _ => 0)

private theorem serialize_prefix {t : TxnCtx} (instr : InstrInfo) (s d a : ResolvedAccount t)
    (args : instr.accounts = #[s.arg, d.arg, a.arg]) (limit : t.keys.size ≤ 256)
    {program : Pubkey} (prog : t.programKey? instr = some program) :
    ∃ sr, serializeParameters flatCfg t instr false = .ok sr ∧ Prefix sr s d a (trailer instr program) := by
  have si := s.index_lt limit
  have di := d.index_lt limit
  have ai := a.index_lt limit
  have n : instr.accounts.size = 3 := by simp [args]
  have a0 : instr.accounts[0]! = s.arg := by simp [args]
  have a1 : instr.accounts[1]! = d.arg := by simp [args]
  have a2 : instr.accounts[2]! = a.arg := by simp [args]
  let first := (Array.replicate 256 (none : Option Nat)).set! s.arg.indexInTxn (some 0)
  by_cases same : s.arg.indexInTxn = d.arg.indexInTxn
  case' pos =>
    have seenD : first[d.arg.indexInTxn]! = some 0 := by
      rw [← same]
      apply Array.getElem!_set!_self
      simpa using si
    have table : thirdRef s d a = first[a.arg.indexInTxn]! := by
      simp only [thirdRef, ite_eq_left same, first]
    cases third : first[a.arg.indexInTxn]! <;> have ref := table.trans third
  case' neg =>
    have seenD : first[d.arg.indexInTxn]! = none := by
      simp only [first, Array.getElem!_set!_ne _ _ _ _ same, seen_none _ di]
    have table : thirdRef s d a = (first.set! d.arg.indexInTxn (some 1))[a.arg.indexInTxn]! := by
      simp only [thirdRef, ite_eq_right same, first]
    cases third : (first.set! d.arg.indexInTxn (some 1))[a.arg.indexInTxn]! <;> have ref := table.trans third
  all_goals
    dsimp only [first] at seenD third
    simp only [serializeParameters, Serialize.run, n, show ¬ 3 > maxInstrAccounts by decide,
      ite_false, prog, loop3, List.forIn_cons, List.forIn_nil, a0, a1, a2,
      Nat.mod_eq_of_lt si, Nat.mod_eq_of_lt di, Nat.mod_eq_of_lt ai, seen_none _ si, seenD, third,
      s.accountAt, d.accountAt, a.accountAt, s.keyAt, d.keyAt, a.keyAt, write_flat,
      show flatCfg.directAccountPointers = false by rfl, Bool.false_eq_true, Bool.not_false,
      Bool.true_and, bind, Except.bind, pure, Except.pure]
    refine ⟨_, rfl, {
      flat := ?_, key0 := ?_, data0 := ?_, key1 := ?_, data1 := ?_, shared := ?_,
      pre0 := ?_, pre1 := ?_, pre2 := by rw [ref]; rfl,
      shared2 := by
        intro i bound ht
        rw [ref] at ht
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals cases ht <;> rfl,
      bytes := by
        simp only [thirdBytes, ref, Option.elim, same, ite_true, ite_false,
          trailer, record, header, flags, flag, duplicate, Serialize.St.pushRegion, Serialize.St.push,
          ByteArray.empty_append, ByteArray.append_assoc] }⟩
  all_goals simp [same, secondStart, nextRecord, Serialize.St.pushRegion,
    Serialize.St.push, Serialize.St.vaddr, Serialize.St.regionsEnd, FlatInput.descriptor,
    zeros_size, word_size, padding, mk_size, Pubkey.size_eq, Nat.add_assoc]

private theorem bytes_in_record {t : TxnCtx} (a : ResolvedAccount t) (pre post : ByteArray)
    {buf : ByteArray} (eq : buf = pre ++ record a ++ post) :
    RecordFields buf pre.size a.key a.account := by
  rw [eq]
  obtain ⟨key, data, len, owner, lamports⟩ := recordBytes a
  exact ⟨(key.prepend pre).append post, (data.prepend pre).append post,
    (len.prepend pre).append post, (owner.prepend pre).append post, (lamports.prepend pre).append post⟩

private theorem account_layout {t : TxnCtx} {sr : Serialized} {s d a : ResolvedAccount t} {tail : ByteArray}
    (limit : t.keys.size ≤ 256) (h : Prefix sr s d a tail) : ThreeLayout sr s d a := by
  have bytes := h.bytes
  have buf := bytes.trans ByteArray.append_assoc
  have src := bytes_in_record s (Serialize.u64le 3) _ (buf.trans ByteArray.append_assoc)
  rw [word_size] at src
  refine ⟨h.flat, ⟨src, h.key0, h.data0⟩, ?_, ?_, h.pre0, h.pre1, ?_, ?_⟩
  · have fields : RecordFields sr.buffer (secondStart s d) d.key d.account := by
      by_cases same : s.arg.indexInTxn = d.arg.indexInTxn
      · simpa only [secondStart, ite_eq_left same, ← (s.same_slot d same).1,
          ← (s.same_slot d same).2] using src
      · simp only [ite_eq_right same] at buf
        simpa only [secondStart, ite_eq_right same, record_end, word_size] using bytes_in_record d _ _ buf
    exact ⟨fields, h.key1, h.data1⟩
  · intro same
    refine ⟨h.shared same, ?_⟩
    rw [buf, ite_eq_left same]
    simpa only [record_end, word_size] using BytesAt.middle (Serialize.u64le 3 ++ record s) (duplicate 0) (thirdBytes s d a ++ tail)
  · intro sa da
    have ref : thirdRef s d a = none := by
      simp only [thirdRef_eq s d a limit, authorityRef, ite_eq_right sa, ite_eq_right da]
    simp only [thirdBytes, ref, Option.elim] at bytes
    exact ⟨by simpa only [pair_end] using bytes_in_record a _ tail bytes,
      by simpa only [ref, Option.elim] using h.pre2⟩
  · intro i ref
    have bound : i < 2 := by
      unfold authorityRef at ref
      split at ref <;> first | cases ref; decide | split at ref <;> cases ref <;> decide
    have index := (thirdRef_eq s d a limit).trans ref
    refine ⟨h.shared2 i bound index, ?_⟩
    simp only [thirdBytes, index, Option.elim] at bytes
    rw [bytes, ← pair_end s d]
    exact BytesAt.middle _ _ _

/-- Actual ABI v1 serialization of three resolved arguments. The third
argument can alias either earlier position. Duplicate records contain the
first instruction index and share its VM metadata. -/
theorem serialize_three {t : TxnCtx} (instr : InstrInfo) (s d a : ResolvedAccount t)
    (args : instr.accounts = #[s.arg, d.arg, a.arg]) (limit : t.keys.size ≤ 256)
    {program : Pubkey} (prog : t.programKey? instr = some program) :
    ∃ sr, serializeParameters flatCfg t instr false = .ok sr ∧ ThreeLayout sr s d a := by
  obtain ⟨sr, ok, h⟩ := serialize_prefix instr s d a args limit prog
  exact ⟨sr, ok, account_layout limit h⟩

/-- Position of the instruction-data length after three physical records. -/
def instructionStart {t : TxnCtx} (s d a : ResolvedAccount t) : Nat :=
  if (authorityRef s d a).isSome then afterPair s d + 8 else nextRecord (afterPair s d) a.account.data.size

/-- Fresh records expose their marker and the signer privilege of the first reference. -/
structure FreshAt (buf : ByteArray) (start : Nat) (arg : InstrAccount) : Prop where
  marker : loadLE64 buf start 1 = 255
  signer : loadLE64 buf (start+1) 1 = if arg.isSigner then 1 else 0

private theorem fresh_at {t : TxnCtx} (a : ResolvedAccount t) (pre post : ByteArray)
    {buf : ByteArray} (eq : buf = pre ++ record a ++ post) : FreshAt buf pre.size a.arg := by
  have raw : BytesAt buf pre.size (flags a.arg a.account) := by
    rw [eq]
    simpa only [header, record, ByteArray.append_assoc] using
      BytesAt.middle pre (flags a.arg a.account) (a.key.bytes ++ a.account.owner.bytes ++
        Serialize.u64le a.account.lamports ++ Serialize.u64le a.account.data.size ++
        a.account.data ++ padding a.account.data.size ++ Serialize.u64le (2^64-1) ++ post)
  constructor
  · exact (raw.loadLE64_eq 0 1 (by rw [flags_size]; decide)).trans (by
      cases h : a.arg.isSigner <;> cases w : a.arg.isWritable <;> cases e : a.account.executable <;>
        simp only [flags, flag, h, w, e] <;> rfl)
  · exact (raw.loadLE64_eq 1 1 (by rw [flags_size]; decide)).trans (by
      cases h : a.arg.isSigner <;> cases w : a.arg.isWritable <;> cases e : a.account.executable <;>
        simp only [flags, flag, h, w, e] <;> rfl)

/-- Fields programs read to dispatch on the input, including the instruction trailer. -/
structure CallLayout {t : TxnCtx} (sr : Serialized) (instr : InstrInfo) (s d a : ResolvedAccount t) : Prop
    extends ThreeLayout sr s d a where
  countBytes : BytesAt sr.buffer 0 (Serialize.u64le 3)
  destFresh : s.arg.indexInTxn ≠ d.arg.indexInTxn → FreshAt sr.buffer (nextRecord 8 s.account.data.size) d.arg
  authorityFresh : s.arg.indexInTxn ≠ a.arg.indexInTxn → d.arg.indexInTxn ≠ a.arg.indexInTxn →
    FreshAt sr.buffer (afterPair s d) a.arg
  instructionLength : BytesAt sr.buffer (instructionStart s d a) (Serialize.u64le instr.data.size)
  instructionData : BytesAt sr.buffer (instructionStart s d a + 8) instr.data

theorem CallLayout.count {t : TxnCtx} {sr : Serialized} {instr : InstrInfo} {s d a : ResolvedAccount t}
    (h : CallLayout sr instr s d a) : loadLE64 sr.buffer 0 1 = 3 :=
  (h.countBytes.loadLE64_eq 0 1 (by decide)).trans (by decide)

theorem CallLayout.countWord {t : TxnCtx} {sr : Serialized} {instr : InstrInfo} {s d a : ResolvedAccount t}
    (h : CallLayout sr instr s d a) : loadLE64 sr.buffer 0 8 = 3 := read_word64 h.countBytes (by decide)

theorem serialize_call {t : TxnCtx} (instr : InstrInfo) (s d a : ResolvedAccount t)
    (args : instr.accounts = #[s.arg, d.arg, a.arg]) (limit : t.keys.size ≤ 256)
    {program : Pubkey} (prog : t.programKey? instr = some program) :
    ∃ sr, serializeParameters flatCfg t instr false = .ok sr ∧ CallLayout sr instr s d a := by
  obtain ⟨sr, ok, h⟩ := serialize_prefix instr s d a args limit prog
  let pair := Serialize.u64le 3 ++ record s ++ (if s.arg.indexInTxn = d.arg.indexInTxn then duplicate 0 else record d)
  let pre := pair ++ thirdBytes s d a
  have bytes : sr.buffer = pre ++ trailer instr program := h.bytes
  have finish : pre.size = instructionStart s d a := by
    simp only [pre, thirdBytes, thirdRef_eq s d a limit, instructionStart]
    cases authorityRef s d a with
    | none =>
      change (pair ++ record a).size = nextRecord (afterPair s d) a.account.data.size
      rw [record_end, show pair.size = afterPair s d from pair_end s d]
    | some i =>
      change (pair ++ duplicate i).size = afterPair s d + 8
      rw [ByteArray.size_append, show pair.size = afterPair s d from pair_end s d]
      rfl
  refine ⟨sr, ok, account_layout limit h, ?_, ?_, ?_, ?_, ?_⟩
  · have head : BytesAt sr.buffer 0 (Serialize.u64le 3) := by
      rw [h.bytes]
      simpa only [ByteArray.empty_append, ByteArray.size_empty, ByteArray.append_assoc] using
        BytesAt.middle ByteArray.empty (Serialize.u64le 3) (record s ++ _ ++ thirdBytes s d a ++ trailer instr program)
    exact head
  · intro sd
    have b := h.bytes
    simp only [ite_eq_right sd, ByteArray.append_assoc] at b
    have eq : sr.buffer = (Serialize.u64le 3 ++ record s) ++ record d ++
        (thirdBytes s d a ++ trailer instr program) := by simpa only [ByteArray.append_assoc] using b
    simpa only [record_end, word_size] using fresh_at d _ _ eq
  · intro sa da
    have b := h.bytes
    simp only [thirdBytes, thirdRef_eq s d a limit, authorityRef, ite_eq_right sa, ite_eq_right da, Option.elim] at b
    simpa only [pair_end] using fresh_at a _ _ b
  · rw [bytes, ← finish]
    simpa only [trailer, ByteArray.append_assoc] using
      BytesAt.middle pre (Serialize.u64le instr.data.size) (instr.data ++ program.bytes)
  · rw [bytes, ← finish]
    simpa only [trailer, ByteArray.append_assoc, ByteArray.size_append, word_size] using
      BytesAt.middle (pre ++ Serialize.u64le instr.data.size) instr.data program.bytes

end Svm.AlignedInput
