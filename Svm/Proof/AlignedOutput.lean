import Svm.Proof.AlignedInput
import Svm.Spec.Runtime.AccountRegions

/-! Writeback for the aligned, contiguous ABI. A record is identified by its
transaction index. The cursor for the next record depends on the original data
length. A duplicate consumes eight bytes and performs no account operations. -/
namespace Svm

namespace AlignedOutput
open Deserialize

/-- Execute a stateful loader action, retaining the exact state on success. -/
def Runs (x : M α) (t : TxnCtx) (v : α) (t' : TxnCtx) : Prop := x.run t = (.ok v, t')

private theorem run_bind (x : M α) (f : α → M β) (t : TxnCtx) :
    (x >>= f).run t = match x.run t with
      | (.ok v, t') => (f v).run t'
      | (.error e, t') => (.error e, t') := by
  rw [ExceptT.run_bind]
  simp only [bind, StateT.bind]
  cases h : x.run t with
  | mk v st => cases v <;> rfl

private theorem run_pure (x : α) (t : TxnCtx) : (pure x : M α).run t = (.ok x, t) := rfl
private theorem run_get (t : TxnCtx) : (get : M TxnCtx).run t = (.ok t, t) := rfl

private theorem run_acct {t : TxnCtx} {i idx : Nat} {a : Account} {instr : InstrInfo}
    (look : t.instrAcct? instr i = some (idx, a)) : (acctOf instr i).run t = (.ok a, t) := by
  simp only [acctOf, run_bind, run_get, look, run_pure]

private theorem run_upd {f : TxnCtx → Except InstrError TxnCtx} {t t' : TxnCtx}
    (h : f t = .ok t') : (upd f).run t = (.ok (), t') := by
  simp only [upd, run_bind, run_get, h]
  rfl

/-- The loader headers for a fixed-size data replacement agree with the
account it is about to update. The payload can be arbitrary. -/
structure FixedRecord (buf : ByteArray) (start : Nat) (a : Account) : Prop where
  owner : Pubkey.ofBytes? (buf.extract (start+40) (start+72)) = some a.owner
  lamports : u64At buf (start+72) = a.lamports
  length : u64At buf (start+80) = a.data.size
  fits : start+88+a.data.size ≤ buf.size
  validLength : a.data.size ≤ maxPermittedDataLength

def payload (buf : ByteArray) (start len : Nat) := buf.extract (start+88) (start+88+len)

theorem payload_size {buf : ByteArray} {start : Nat} {a : Account}
    (record : FixedRecord buf start a) : (payload buf start a.data.size).size = a.data.size := by
  simp [payload, Nat.min_eq_left record.fits]

/-- A repeated position observes the first write. It neither reads the
marker or any purported second header nor invokes an account setter. -/
theorem duplicate {cfg : SerializeCfg} {instr : InstrInfo} {i start : Nat} {seen : Array Nat}
    (pre : Array Nat) (buf : ByteArray) (t : TxnCtx)
    (alias : seen.contains (instr.accounts[i]!.indexInTxn) = true) :
    Runs (abiV1Step cfg instr pre buf i (start, seen)) t (.yield (start+8, seen)) t := by
  simp only [Runs, abiV1Step, alias, ite_true, run_pure]

/-- A fresh, fixed-size record replaces just this account's data.
An unchanged payload is accepted even when the reference cannot write. -/
theorem fresh {instr : InstrInfo} {i start : Nat} {seen : Array Nat} {pre : Array Nat}
    {buf : ByteArray} {t : TxnCtx} {arg : InstrAccount} {a : Account}
    (pos : instr.accounts[i]? = some arg) (slot : t.accounts[arg.indexInTxn]? = some a)
    (first : seen.contains arg.indexInTxn = false) (len : pre[i]! = a.data.size)
    (record : FixedRecord buf start a)
    (allowed : t.canDataBeResized instr i a.data.size = .ok () ∨ payload buf start a.data.size = a.data) :
    Runs (abiV1Step AlignedInput.flatCfg instr pre buf i (start, seen)) t
      (.yield (AlignedInput.nextRecord start a.data.size, seen.push arg.indexInTxn))
      (t.setAccount arg.indexInTxn {a with data := payload buf start a.data.size}) := by
  let data := payload buf start a.data.size
  let out := t.setAccount arg.indexInTxn {a with data}
  have ia : instr.accounts[i]! = arg := by
    obtain ⟨hi, eq⟩ := Array.getElem?_eq_some_iff.mp pos
    exact (getElem!_pos instr.accounts i hi).trans eq
  have look : t.instrAcct? instr i = some (arg.indexInTxn, a) := by simp [TxnCtx.instrAcct?, pos, slot]
  have updated : out.instrAcct? instr i = some (arg.indexInTxn, {a with data}) := by
    simp [out, TxnCtx.instrAcct?, pos, t.accounts_setAccount slot]
  have sz : data.size = a.data.size := payload_size record
  have next : start+88 + (maxPermittedDataIncrease + a.data.size +
      (Serialize.alignUp a.data.size bpfAlignOfU128 - a.data.size)) + 8 =
      AlignedInput.nextRecord start a.data.size := by unfold AlignedInput.nextRecord; omega
  have own : Pubkey.ofBytes? (buf.extract (start+40) (start+40+32)) = some a.owner := record.owner
  change (abiV1Step _ _ _ _ _ _).run t = (.ok _, out)
  have extracted : buf.extract (start+88) (start+88+a.data.size) = data := rfl
  simp only [abiV1Step, ia, first, Bool.false_eq_true, ite_false, run_bind, run_acct look,
    record.lamports, ne_eq, eq_self, not_true_eq_false, len, record.length, Nat.sub_self, Nat.not_lt_zero,
    Nat.not_lt_of_ge record.validLength, or_self, AlignedInput.flatCfg, Bool.not_false, Bool.false_and,
    ite_true, Nat.not_lt_of_ge record.fits, run_get, extracted, own, next]
  cases perm : t.canDataBeResized instr i a.data.size with
  | ok u =>
    cases u
    have wrote : t.setDataFromSlice instr i data = .ok out := by
      simp [TxnCtx.setDataFromSlice, sz, perm, look, bind, Except.bind, pure, Except.pure, out]
    simp only [run_bind, run_upd (f := fun x => x.setDataFromSlice instr i data) wrote,
      run_acct updated, eq_self, not_true_eq_false, ite_false, run_pure]
  | error e =>
    have eq : data = a.data := allowed.resolve_left (by simp [perm])
    have same : out = t := by simpa only [out, eq] using t.setAccount_self slot
    simp only [eq, eq_self, not_true_eq_false, or_self, ite_false, run_bind, run_acct look, run_pure, same]

/-- A copied flat descriptor has no associated account. Synchronizing VM
regions before deserialization transfers only the runtime's allocation total. -/
theorem pull_flat {sr : Serialized} (desc : sr.regions = #[FlatInput.descriptor sr.buffer.size])
    (instr : InstrInfo) (t : TxnCtx) (mem : Memory) :
    pullAccounts sr.regions instr t mem = {t with resizeDelta := mem.resizeDelta} := by
  simp only [pullAccounts, desc, ← Array.foldl_toList, Array.toList_zip]
  cases mem.input.toList <;> rfl

/-- Synchronizing and copying an unmodified flat VM input gives the original
deserialization, including its result and its full transaction state. -/
theorem writeback_original {sr : Serialized} (desc : sr.regions = #[FlatInput.descriptor sr.buffer.size])
    (cfg : SerializeCfg) (instr : InstrInfo) (t : TxnCtx) (mem : Memory) (deprecated : Bool)
    (input : mem.input = sr.inputRegions t instr) (delta : mem.resizeDelta = t.resizeDelta) :
    deserializeParameters cfg (pullAccounts sr.regions instr t mem) instr deprecated sr.preLens
      (sr.bufferAfter mem.input) = deserializeParameters cfg t instr deprecated sr.preLens sr.buffer := by
  rw [pull_flat desc, delta, input, FlatInput.inputRegions desc, FlatInput.bufferAfter desc rfl]

/-- Compose the three actual iterations of the aligned loader. -/
theorem three_steps {cfg : SerializeCfg} {instr : InstrInfo} {pre : Array Nat} {buf : ByteArray}
    {t t₁ t₂ t₃ : TxnCtx} {c₁ c₂ c₃ : Nat × Array Nat}
    (n : instr.accounts.size = 3)
    (s₀ : Runs (abiV1Step cfg instr pre buf 0 (8, #[])) t (.yield c₁) t₁)
    (s₁ : Runs (abiV1Step cfg instr pre buf 1 c₁) t₁ (.yield c₂) t₂)
    (s₂ : Runs (abiV1Step cfg instr pre buf 2 c₂) t₂ (.yield c₃) t₃) :
    deserializeParameters cfg t instr false pre buf = (.ok (), t₃) := by
  let step := abiV1Step cfg instr pre buf
  have loop : forIn [0:3] (8, #[]) step = forIn [0, 1, 2] (8, #[]) step := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  dsimp only [step] at loop
  change (abiV1 cfg instr pre buf).run t = _
  unfold Runs at s₀ s₁ s₂
  simp only [abiV1, n, loop, List.forIn_cons, List.forIn_nil, run_bind, s₀, s₁, s₂, run_pure]

/-- The two unbounded account fields that must fit the aligned loader's encoding and size limit. -/
def AccountFits (a : Account) : Prop := a.lamports < 2^64 ∧ a.data.size ≤ maxPermittedDataLength

/-- The aligned ABI represents an admissible account's entire data length. -/
theorem AccountFits.dataSize_word {a : Account} (fits : AccountFits a) :
    (UInt64.ofNat a.data.size).toNat = a.data.size :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt fits.2 (by decide : maxPermittedDataLength < UInt64.size))

private theorem unchanged {instr : InstrInfo} {i start : Nat} {seen : Array Nat} {pre : Array Nat}
    {buf : ByteArray} {t : TxnCtx} {arg : InstrAccount} {a : Account} {key : Pubkey}
    (pos : instr.accounts[i]? = some arg) (slot : t.accounts[arg.indexInTxn]? = some a)
    (first : seen.contains arg.indexInTxn = false) (len : pre[i]! = a.data.size)
    (fields : AlignedInput.RecordFields buf start key a) (bounds : AccountFits a) :
    Runs (abiV1Step AlignedInput.flatCfg instr pre buf i (start, seen)) t
      (.yield (AlignedInput.nextRecord start a.data.size, seen.push arg.indexInTxn)) t := by
  have record : FixedRecord buf start a :=
    ⟨AlignedInput.read_key fields.ownerBytes, AlignedInput.read_word fields.lamportWord bounds.1,
      AlignedInput.read_word fields.lengthWord (Nat.lt_of_le_of_lt bounds.2 (by decide)),
      fields.data.fits, bounds.2⟩
  have same : payload buf start a.data.size = a.data := fields.data.extract
  have step := fresh pos slot first len record (.inr same)
  simpa only [same, show {a with data := a.data} = a from rfl, t.setAccount_self slot] using step

/-- The aligned loader accepts an unmodified serialization and returns the
entire original transaction context, for all alias patterns of three positions
and arbitrary signer, writable, owner and allocation-counter values. -/
theorem roundtrip_of_layout {t : TxnCtx} (instr : InstrInfo) (s d a : ResolvedAccount t)
    (args : instr.accounts = #[s.arg, d.arg, a.arg]) {sr : Serialized}
    (layout : AlignedInput.ThreeLayout sr s d a)
    (sb : AccountFits s.account) (db : AccountFits d.account) (ab : AccountFits a.account) :
    deserializeParameters AlignedInput.flatCfg t instr false sr.preLens sr.buffer = (.ok (), t) := by
  let seen := if s.arg.indexInTxn = d.arg.indexInTxn then #[s.arg.indexInTxn]
    else #[s.arg.indexInTxn, d.arg.indexInTxn]
  have p₀ : instr.accounts[0]? = some s.arg := by simp [args]
  have p₁ : instr.accounts[1]? = some d.arg := by simp [args]
  have p₂ : instr.accounts[2]? = some a.arg := by simp [args]
  have sStep := unchanged (seen := #[]) p₀ s.accountAt (by simp) layout.preLen0 layout.source.toRecordFields sb
  have dStep : Runs (abiV1Step AlignedInput.flatCfg instr sr.preLens sr.buffer 1
      (AlignedInput.nextRecord 8 s.account.data.size, #[s.arg.indexInTxn])) t
      (.yield (AlignedInput.afterPair s d, seen)) t := by
    by_cases sd : s.arg.indexInTxn = d.arg.indexInTxn
    · simp only [AlignedInput.afterPair, seen, ite_eq_left sd]
      apply duplicate
      simp [args, sd]
    · simp only [AlignedInput.afterPair, seen, ite_eq_right sd]
      have dest := layout.destination
      rw [ite_eq_right sd] at dest
      exact unchanged p₁ d.accountAt (by simpa using Ne.symm sd) (layout.preLen1 sd) dest.toRecordFields db
  have n : instr.accounts.size = 3 := by simp [args]
  have finish {c} (last : Runs (abiV1Step AlignedInput.flatCfg instr sr.preLens sr.buffer 2
      (AlignedInput.afterPair s d, seen)) t (.yield c) t) := three_steps n sStep dStep last
  by_cases found : seen.contains a.arg.indexInTxn = true
  · exact finish (duplicate sr.preLens sr.buffer t
      (by simpa only [show instr.accounts[2]! = a.arg by simp [args]] using found))
  · have apart : s.arg.indexInTxn ≠ a.arg.indexInTxn ∧ d.arg.indexInTxn ≠ a.arg.indexInTxn := by
      by_cases sd : s.arg.indexInTxn = d.arg.indexInTxn
      · have da : a.arg.indexInTxn ≠ d.arg.indexInTxn := by simpa [seen, sd] using found
        exact ⟨fun h => da (h.symm.trans sd), da.symm⟩
      · have h : a.arg.indexInTxn ≠ s.arg.indexInTxn ∧ a.arg.indexInTxn ≠ d.arg.indexInTxn := by
          simpa [seen, sd] using found
        exact ⟨h.1.symm, h.2.symm⟩
    obtain ⟨ar, len⟩ := layout.authority apart.1 apart.2
    exact finish (unchanged p₂ a.accountAt (by simpa using found) len ar ab)

/-- Actual aligned serialization followed by actual deserialization is the
identity on the transaction, for all three-argument alias patterns. -/
theorem roundtrip_three {t : TxnCtx} (instr : InstrInfo) (s d a : ResolvedAccount t)
    (args : instr.accounts = #[s.arg, d.arg, a.arg]) (limit : t.keys.size ≤ 256)
    {prog : Pubkey} (program : t.programKey? instr = some prog)
    (sb : AccountFits s.account) (db : AccountFits d.account) (ab : AccountFits a.account) :
    ∃ sr, serializeParameters AlignedInput.flatCfg t instr false = .ok sr ∧
      deserializeParameters AlignedInput.flatCfg t instr false sr.preLens sr.buffer = (.ok (), t) := by
  obtain ⟨sr, serialized, layout⟩ := AlignedInput.serialize_three instr s d a args limit program
  exact ⟨sr, serialized, roundtrip_of_layout instr s d a args layout sb db ab⟩

private theorem can_replace {instr : InstrInfo} {i : Nat} {t : TxnCtx} {arg : InstrAccount}
    {a : Account} (pos : instr.accounts[i]? = some arg) (slot : t.accounts[arg.indexInTxn]? = some a)
    (own : t.programKey? instr = some a.owner) (write : arg.isWritable = true)
    (bound : a.data.size ≤ maxPermittedDataLength) (delta : t.resizeDelta ≤ maxAccountDataAllocsPerTxn) :
    t.canDataBeResized instr i a.data.size = .ok () := by
  simp [TxnCtx.canDataBeResized, TxnCtx.canDataBeChanged, TxnCtx.instrAcct?, TxnCtx.instrAccount?,
    pos, slot, own, write, Nat.not_lt_of_ge bound, Int.not_lt_of_ge delta]

/-- Copy back two distinct accounts in transaction-slot order. A third
reference to either slot is skipped. A fresh third account with unchanged
payload is preserved for any signer, owner, and writable flags. -/
theorem write_three {t : TxnCtx} (instr : InstrInfo) (s d a : ResolvedAccount t)
    (args : instr.accounts = #[s.arg, d.arg, a.arg]) (sd : s.arg.indexInTxn ≠ d.arg.indexInTxn)
    {prog : Pubkey} (program : t.programKey? instr = some prog)
    (sw : s.arg.isWritable = true) (so : s.account.owner = prog)
    (dw : d.arg.isWritable = true) (dOwner : d.account.owner = prog)
    (delta : Int) (budget : delta ≤ maxAccountDataAllocsPerTxn)
    (pre : Array Nat) (buf : ByteArray)
    (slen : pre[0]! = s.account.data.size) (dlen : pre[1]! = d.account.data.size)
    (sr : FixedRecord buf 8 s.account)
    (dr : FixedRecord buf (AlignedInput.nextRecord 8 s.account.data.size) d.account)
    (third : s.arg.indexInTxn ≠ a.arg.indexInTxn → d.arg.indexInTxn ≠ a.arg.indexInTxn →
      let start := AlignedInput.nextRecord (AlignedInput.nextRecord 8 s.account.data.size) d.account.data.size
      FixedRecord buf start a.account ∧ pre[2]! = a.account.data.size ∧
        payload buf start a.account.data.size = a.account.data) :
    let base := {t with resizeDelta := delta}
    let s' := {s.account with data := payload buf 8 s.account.data.size}
    let d' := {d.account with data := payload buf (AlignedInput.nextRecord 8 s.account.data.size) d.account.data.size}
    deserializeParameters AlignedInput.flatCfg base instr false pre buf =
      (.ok (), (base.setAccount s.arg.indexInTxn s').setAccount d.arg.indexInTxn d') := by
  let destStart := AlignedInput.nextRecord 8 s.account.data.size
  let authorityStart := AlignedInput.nextRecord destStart d.account.data.size
  let base := {t with resizeDelta := delta}
  let s' := {s.account with data := payload buf 8 s.account.data.size}
  let d' := {d.account with data := payload buf destStart d.account.data.size}
  let t₁ := base.setAccount s.arg.indexInTxn s'
  let t₂ := t₁.setAccount d.arg.indexInTxn d'
  have n : instr.accounts.size = 3 := by simp [args]
  have p₀ : instr.accounts[0]? = some s.arg := by simp [args]
  have p₁ : instr.accounts[1]? = some d.arg := by simp [args]
  have p₂ : instr.accounts[2]? = some a.arg := by simp [args]
  have sSlot : base.accounts[s.arg.indexInTxn]? = some s.account := s.accountAt
  have dSlot : t₁.accounts[d.arg.indexInTxn]? = some d.account := by
    rw [TxnCtx.accounts_setAccount base sSlot, ite_eq_right sd]
    exact d.accountAt
  have sPerm := can_replace (t := base) p₀ sSlot (so ▸ program) sw sr.validLength budget
  have dPerm := can_replace (t := t₁) p₁ dSlot (dOwner ▸ program) dw dr.validLength budget
  have sStep := fresh (start := 8) (seen := #[]) p₀ sSlot (by simp) slen sr (.inl sPerm)
  have dStep := fresh (start := destStart) (seen := #[s.arg.indexInTxn]) p₁ dSlot
    (by simpa using Ne.symm sd) dlen dr (.inl dPerm)
  have finish {c} (last : Runs (abiV1Step AlignedInput.flatCfg instr pre buf 2
      (authorityStart, #[s.arg.indexInTxn, d.arg.indexInTxn])) t₂ (.yield c) t₂) :=
    three_steps n sStep dStep last
  by_cases seen : (#[s.arg.indexInTxn, d.arg.indexInTxn]).contains a.arg.indexInTxn = true
  · exact finish (duplicate pre buf t₂ (by simpa only [show instr.accounts[2]! = a.arg by simp [args]] using seen))
  · have apart : s.arg.indexInTxn ≠ a.arg.indexInTxn ∧ d.arg.indexInTxn ≠ a.arg.indexInTxn := by
      have h : a.arg.indexInTxn ≠ s.arg.indexInTxn ∧ a.arg.indexInTxn ≠ d.arg.indexInTxn := by simpa using seen
      exact ⟨h.1.symm, h.2.symm⟩
    have aSlot : t₂.accounts[a.arg.indexInTxn]? = some a.account := by
      rw [TxnCtx.accounts_setAccount t₁ dSlot, ite_eq_right apart.2,
        TxnCtx.accounts_setAccount base sSlot, ite_eq_right apart.1]
      exact a.accountAt
    obtain ⟨ar, alen, untouched⟩ := third apart.1 apart.2
    have h := fresh (start := authorityStart) (seen := #[s.arg.indexInTxn, d.arg.indexInTxn]) p₂ aSlot
      (by simpa using seen) alen ar (.inr untouched)
    change payload buf authorityStart a.account.data.size = a.account.data at untouched
    rw [untouched] at h
    exact finish ((t₂.setAccount_self aSlot) ▸ h)

end AlignedOutput
end Svm
