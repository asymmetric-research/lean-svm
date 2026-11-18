import Svm.Examples.PToken.TransferExit
import Svm.Proof.AlignedOutput

/-! The distinct, non-native transfer suffix through the loader's account
writeback. All account identities refer to the original transaction tables. -/
namespace Svm.Examples.PToken.FlatTransfer

private theorem fixed_record {b out : ByteArray} {amount : U64} {start : Nat} {key : Pubkey} {acc : Account}
    (fields : AlignedInput.RecordFields b start key acc) (update : FieldsUpdated b out amount)
    (src : start+88 ≤ sourceOffset ∨ sourceOffset+8 ≤ start+40)
    (dst : start+88 ≤ destOffset ∨ destOffset+8 ≤ start+40)
    (lamps : acc.lamports < 2^64) (limit : acc.data.size ≤ maxPermittedDataLength) :
    AlignedOutput.FixedRecord out start acc := by
  have owner := update.keep fields.ownerBytes (by rw [acc.owner.size_eq]; omega) (by rw [acc.owner.size_eq]; omega)
  have bounds : start+88 ≤ b.size := Nat.le_trans (Nat.le_add_right ..) fields.data.fits
  have lamportRead := update.read_other (start+72) 8 (by omega) (by omega) (by omega)
  have lengthRead := update.read_other (start+80) 8 (by omega) (by omega) (by omega)
  refine ⟨?_, lamportRead.trans (AlignedInput.read_word fields.lamportWord lamps),
    lengthRead.trans (AlignedInput.read_word fields.lengthWord
      (Nat.lt_of_le_of_lt limit (by decide))), update.2.2.1 ▸ fields.data.fits, limit⟩
  exact AlignedInput.read_key owner

/-- The exact token data at the two transaction slots after writeback.
Both accounts retain their other fields, and every other complete account and
the key table are preserved. -/
structure Posted {t : TxnCtx} (s d : ResolvedAccount t) (out : ByteArray) (final : TxnCtx)
    (delta : Int := final.resizeDelta) : Prop where
  context : final = {t with accounts := final.accounts, resizeDelta := delta}
  source : final.accounts[s.arg.indexInTxn]? = some {s.account with
    data := out.extract sourceDataOffset (sourceDataOffset + tokenAccountSize)}
  destination : final.accounts[d.arg.indexInTxn]? = some {d.account with
    data := out.extract destDataOffset (destDataOffset + tokenAccountSize)}
  other : ∀ j, s.arg.indexInTxn ≠ j → d.arg.indexInTxn ≠ j → final.accounts[j]? = t.accounts[j]?

theorem Posted.keys {t final : TxnCtx} {s d : ResolvedAccount t} {out : ByteArray} {delta : Int}
    (h : Posted s d out final delta) : final.keys = t.keys := by
  have eq := congrArg TxnCtx.keys h.context
  exact eq

/-- Any account observation independent of the data bytes is unchanged at
every slot, including missing slots. -/
theorem Posted.observe {t final : TxnCtx} {s d : ResolvedAccount t} {out : ByteArray} {delta : Int}
    (h : Posted s d out final delta) (observe : Account → α)
    (keep : ∀ (a : Account) (data : ByteArray), observe {a with data} = observe a) (i : Nat) :
    final.accounts[i]?.map observe = t.accounts[i]?.map observe := by
  by_cases source : s.arg.indexInTxn = i
  · subst i
    rw [h.source, s.accountAt, Option.map_some, Option.map_some, keep]
  by_cases dest : d.arg.indexInTxn = i
  · subst i
    rw [h.destination, d.accountAt, Option.map_some, Option.map_some, keep]
  rw [h.other i source dest]

/-- Any output with the transfer's byte frame is accepted by the actual
flat loader for two writable, program-owned token accounts. -/
theorem post_fields {t : TxnCtx} (instr : InstrInfo) (s d a : ResolvedAccount t)
    (args : instr.accounts = #[s.arg, d.arg, a.arg]) {prog : Pubkey}
    (program : t.programKey? instr = some prog) {sr : Serialized} (layout : AlignedInput.ThreeLayout sr s d a)
    (apart : s.key ≠ d.key) (slen : s.account.data.size = tokenAccountSize)
    (dlen : d.account.data.size = tokenAccountSize)
    (sw : s.arg.isWritable = true) (so : s.account.owner = prog)
    (dw : d.arg.isWritable = true) (dOwner : d.account.owner = prog)
    (sLam : s.account.lamports < 2^64) (dLam : d.account.lamports < 2^64)
    (aLam : a.account.lamports < 2^64) (aLen : a.account.data.size ≤ maxPermittedDataLength)
    (mem : Memory) (budget : mem.resizeDelta ≤ maxAccountDataAllocsPerTxn)
    {amount : U64} (update : FieldsUpdated sr.buffer (sr.bufferAfter mem.input) amount) :
    let out := sr.bufferAfter mem.input
    ∃ final, deserializeParameters AlignedInput.flatCfg (pullAccounts sr.regions instr t mem)
      instr false sr.preLens out = (.ok (), final) ∧ Posted s d out final mem.resizeDelta := by
  let out := sr.bufferAfter mem.input
  have slots := s.index_ne_of_key_ne d apart
  have ds : AlignedInput.nextRecord 8 s.account.data.size = 0x2910 := by rw [slen]; decide
  have ats : AlignedInput.nextRecord (AlignedInput.nextRecord 8 s.account.data.size) d.account.data.size =
      0x5218 := by rw [ds, dlen]; decide
  have dest := layout.destination
  rw [ite_eq_right slots, ds] at dest
  have sRec := fixed_record layout.source.toRecordFields update (by decide) (by decide) sLam
    (slen ▸ (by decide : tokenAccountSize ≤ maxPermittedDataLength))
  have dRec := fixed_record dest.toRecordFields update (by decide) (by decide) dLam
    (dlen ▸ (by decide : tokenAccountSize ≤ maxPermittedDataLength))
  have loaded := AlignedOutput.write_three instr s d a args slots program sw so dw dOwner
    mem.resizeDelta budget sr.preLens out layout.preLen0 (layout.preLen1 slots) sRec (ds ▸ dRec) (by
      intro sa da
      obtain ⟨ar, pre⟩ := layout.authority sa da
      dsimp only
      rw [AlignedInput.afterPair, ite_eq_right slots, ats] at ar
      rw [ats]
      have untouched := update.keep ar.data (Or.inr (by decide)) (Or.inr (by decide))
      exact ⟨fixed_record ar update (by decide) (by decide) aLam aLen, pre, untouched.extract⟩)
  dsimp only at loaded ⊢
  rw [AlignedOutput.pull_flat layout.regions]
  refine ⟨_, loaded, ?_⟩
  let base := {t with resizeDelta := mem.resizeDelta}
  have sSlot : base.accounts[s.arg.indexInTxn]? = some s.account := s.accountAt
  have first := base.accounts_setAccount sSlot {s.account with data := AlignedOutput.payload out 8 s.account.data.size}
  have dSlot := (first d.arg.indexInTxn).trans ((ite_eq_right slots).trans d.accountAt)
  have second := TxnCtx.accounts_setAccount _ dSlot {d.account with
    data := AlignedOutput.payload out (AlignedInput.nextRecord 8 s.account.data.size) d.account.data.size}
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [second, ite_eq_right slots.symm, first, ite_eq_left rfl, slen]
    rfl
  · rw [second, ite_eq_left rfl, ds, dlen]
    rfl
  · intro j sj dj
    rw [second, ite_eq_right dj, first, ite_eq_right sj]

/-- From the pinned-code suffix's entry conditions through a status-zero
VM return, region synchronization and successful loader deserialization.
The two actual transaction accounts have the mathematical debit and credit. -/
theorem resolved_writeback {t : TxnCtx} (instr : InstrInfo) (s d a : ResolvedAccount t)
    (args : instr.accounts = #[s.arg, d.arg, a.arg]) (limit : t.keys.size ≤ 256)
    {prog : Pubkey} (program : t.programKey? instr = some prog) {sr : Serialized}
    (serialized : serializeParameters AlignedInput.flatCfg t instr false = .ok sr)
    (apart : s.key ≠ d.key) (slen : s.account.data.size = tokenAccountSize)
    (dlen : d.account.data.size = tokenAccountSize) (nonNative : loadLE s.account.data 109 1 = 0)
    (sw : s.arg.isWritable = true) (so : s.account.owner = prog)
    (dw : d.arg.isWritable = true) (dOwner : d.account.owner = prog)
    (sLam : s.account.lamports < 2^64) (dLam : d.account.lamports < 2^64)
    (aLam : a.account.lamports < 2^64) (aLen : a.account.data.size ≤ maxPermittedDataLength)
    (p : Program) (m : Machine) (block : HasTransferBlock p) (tail : HasTransferReturn p)
    (pc : m.pc = 5183) (outer : m.frames = []) (base : m.getReg 1 = inputRegionStart)
    (entry : m.mem.input = sr.inputRegions t instr) (budget : m.mem.resizeDelta ≤ maxAccountDataAllocsPerTxn)
    (src : m.getReg 3 = readU64LE s.account.data amountOffset)
    (supply : U64) (rest : Nat) (inv : SupplyInvariant (readU64LE s.account.data amountOffset)
      (readU64LE d.account.data amountOffset) supply rest)
    (enough : m.getReg 2 ≤ readU64LE s.account.data amountOffset) :
    ∃ last final, ExitsIn p 9 m last ∧ last.getReg 0 = 0 ∧
      let out := sr.bufferAfter last.mem.input
      deserializeParameters AlignedInput.flatCfg (pullAccounts sr.regions instr t last.mem)
        instr false sr.preLens out = (.ok (), final) ∧ Posted s d out final m.mem.resizeDelta ∧
      FieldsUpdated sr.buffer out (m.getReg 2) ∧
      ∃ src' dst', final.accounts[s.arg.indexInTxn]? = some src' ∧ final.accounts[d.arg.indexInTxn]? = some dst' ∧
        let balance := fun (acc : Account) => (readU64LE acc.data amountOffset).toNat
        balance src' + (m.getReg 2).toNat = balance s.account ∧
        balance dst' = balance d.account + (m.getReg 2).toNat ∧
        balance src' + balance dst' = balance s.account + balance d.account := by
  obtain ⟨last, exits, ok, delta, update, debit, credit⟩ := resolved_exit instr s d a args limit
    program serialized apart slen dlen nonNative p m block tail pc outer base entry src supply rest inv enough
  obtain ⟨sr', hs, layout⟩ := AlignedInput.serialize_three instr s d a args limit program
  have eq := Except.ok.inj (hs.symm.trans serialized)
  subst sr'
  obtain ⟨final, wrote, slots⟩ := post_fields instr s d a args program layout apart slen dlen
    sw so dw dOwner sLam dLam aLam aLen last.mem (delta ▸ budget) update
  rw [delta] at slots
  refine ⟨last, final, exits, ok, wrote, slots, update, _, _, slots.source, slots.destination, debit, credit, ?_⟩
  change (accountAmount (sr.bufferAfter last.mem.input) sourceDataOffset).toNat +
    (accountAmount (sr.bufferAfter last.mem.input) destDataOffset).toNat =
    (readU64LE s.account.data amountOffset).toNat + (readU64LE d.account.data amountOffset).toNat
  rw [credit, ← debit]
  omega

end Svm.Examples.PToken.FlatTransfer
