import Svm.Examples.PToken.TransferReadback
import Svm.Proof.AlignedInput

namespace Svm.Examples.PToken

/-- The non-native continuation and its outer return, in execution order. -/
def returnWords : List (Nat × U64) :=
  [(5188, 0xb7), (5189, 0xcd1371), (5190, 0x1fa8f0355), (3798, 0x95)]

def HasTransferReturn (p : Program) : Prop :=
  p.instrAt 5188 = some (.alu .w64 .mov 0 (.imm 0)) ∧
  p.instrAt 5189 = some (.load .b 3 1 205) ∧
  p.instrAt 5190 = some (.jmp .w64 .ne 3 (.imm 1) 0xfa8f) ∧
  p.instrAt 3798 = some .exit

theorem hasTransferReturn_of_words {p : Program} (version : p.version = .v0)
    (raw : ∀ pc word, (pc, word) ∈ returnWords → p.text[pc]? = some word) : HasTransferReturn p := by
  have w0 := raw 5188 0xb7 (by decide)
  have w1 := raw 5189 0xcd1371 (by decide)
  have w2 := raw 5190 0x1fa8f0355 (by decide)
  have w3 := raw 3798 0x95 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Program.instrAt, w0, w1, w2, w3, version, Option.bind_some] <;> decide

private theorem nonNative_return {p : Program} (m : Machine) (code : HasTransferReturn p)
    (pc : m.pc = 5188) (outer : m.frames = []) {loc : Loc}
    (addr : m.mem.translate p.memCfg (m.getReg 1 + 205) 1 false = some loc)
    (tag : m.mem.load loc 1 = 0) :
    ∃ m', ExitsIn p 4 m m' ∧ m'.getReg 0 = 0 ∧ m'.mem = m.mem := by
  obtain ⟨i0, i1, i2, i3⟩ := code
  let m1 := (m.setReg 0 0).advance
  let m2 := (m1.setReg 3 0).advance
  let m3 := m2.setPc 3798
  refine ⟨m3, ?_, by simp [m1, m2, m3, sbpf], by simp [m1, m2, m3, sbpf]⟩
  apply ExitsIn.next_at pc i0 (m₁ := m1) (by simp [m1, sbpf])
  apply ExitsIn.next_at (by simp [m1, pc, sbpf]) i1 (m₁ := m2)
  · simp [m1, m2, sbpf, MemSz.bytes, addr, tag]
  apply ExitsIn.next_at (by simp [m1, m2, pc, sbpf]) i2 (m₁ := m3)
  · simp [m1, m2, m3, pc, sbpf]
  exact ExitsIn.exit_at (by simp [m3, sbpf]) i3 (by simp [m1, m2, m3, outer, sbpf])

namespace FlatTransfer

/-- A successful run of the last nine instructions of a distinct non-native
transfer, measured against the two accounts and keys resolved by the actual serializer. -/
theorem resolved_exit {t : TxnCtx} (instr : InstrInfo) (s d a : ResolvedAccount t)
    (args : instr.accounts = #[s.arg, d.arg, a.arg]) (limit : t.keys.size ≤ 256)
    {program : Pubkey} (prog : t.programKey? instr = some program) {sr : Serialized}
    (serialized : serializeParameters AlignedInput.flatCfg t instr false = .ok sr)
    (distinct : s.key ≠ d.key) (slen : s.account.data.size = tokenAccountSize)
    (dlen : d.account.data.size = tokenAccountSize) (nonNative : loadLE s.account.data 109 1 = 0)
    (p : Program) (m : Machine) (block : HasTransferBlock p) (tail : HasTransferReturn p)
    (pc : m.pc = 5183) (outer : m.frames = []) (base : m.getReg 1 = inputRegionStart)
    (entry : m.mem.input = sr.inputRegions t instr)
    (sourceReg : m.getReg 3 = readU64LE s.account.data amountOffset)
    (supply : U64) (rest : Nat) (inv : SupplyInvariant (readU64LE s.account.data amountOffset)
      (readU64LE d.account.data amountOffset) supply rest)
    (enough : m.getReg 2 ≤ readU64LE s.account.data amountOffset) :
    ∃ m', ExitsIn p 9 m m' ∧ m'.getReg 0 = 0 ∧ m'.mem.resizeDelta = m.mem.resizeDelta ∧
      let out := sr.bufferAfter m'.mem.input
      FieldsUpdated sr.buffer out (m.getReg 2) ∧
      (accountAmount out sourceDataOffset).toNat + (m.getReg 2).toNat =
        (readU64LE s.account.data amountOffset).toNat ∧
      (accountAmount out destDataOffset).toNat =
        (readU64LE d.account.data amountOffset).toNat + (m.getReg 2).toNat := by
  obtain ⟨sr', ok, layout⟩ := AlignedInput.serialize_three instr s d a args limit prog
  have eq := Except.ok.inj (ok.symm.trans serialized)
  subst sr'
  have slots := s.index_ne_of_key_ne d distinct
  have start : AlignedInput.nextRecord 8 tokenAccountSize = 0x2910 := by decide
  have dest : AlignedInput.AccountAt sr 1 0x2910 d := by simpa [slots, slen, start] using layout.destination
  have srcBytes : BytesAt sr.buffer sourceDataOffset s.account.data := layout.source.data
  have dstBytes : BytesAt sr.buffer destDataOffset d.account.data := dest.data
  have srcWord : wordAt sr.buffer sourceOffset = readU64LE s.account.data amountOffset :=
    srcBytes.readU64LE_eq _ (by rw [slen]; decide)
  have dstWord : wordAt sr.buffer destOffset = readU64LE d.account.data amountOffset :=
    dstBytes.readU64LE_eq _ (by rw [dlen]; decide)
  have room : destDataOffset + tokenAccountSize ≤ sr.buffer.size := dlen ▸ dstBytes.fits
  have blockRoom := Nat.le_trans (by decide : destOffset + 8 ≤ destDataOffset + tokenAccountSize) room
  obtain ⟨mid, bytes, steps, midPc, midBase, midFrames, midDelta, regions, update⟩ :=
    readback_state p m sr.buffer supply rest block pc base
      (entry.trans (FlatInput.inputRegions layout.regions t instr)) blockRoom
      (sourceReg.trans srcWord.symm) (by simpa only [srcWord, dstWord] using inv) (by simpa only [srcWord] using enough)
  have tagRoom := Nat.le_trans (by decide : 205 + 1 ≤ destOffset + 8) blockRoom
  have tagRead : loadLE bytes 205 1 = 0 :=
    (update.read_other 205 1 tagRoom (by decide) (by decide)).trans
      ((srcBytes.loadLE_eq 109 1 (by rw [slen]; decide)).trans nonNative)
  have addr := FlatInput.translate regions p.memCfg 205 1 false (by decide) (update.2.2.1 ▸ tagRoom)
  obtain ⟨last, returns, status, mem⟩ := nonNative_return mid tail midPc (midFrames.trans outer) (loc := ⟨.input 0, 205⟩)
    (by rw [midBase, base]; exact addr) (by simp [Memory.load, FlatInput.bytes_eq regions, loadLE64_eq_ofNat, tagRead])
  refine ⟨last, steps.then_exit returns, status, mem ▸ midDelta, ?_⟩
  dsimp only
  rw [mem, regions, FlatInput.bufferAfter layout.regions update.2.2.1]
  refine ⟨update, ?_, ?_⟩
  · have srcRoom : sourceDataOffset + tokenAccountSize ≤ bytes.size := by
      rw [update.2.2.1, ← slen]
      exact srcBytes.fits
    rw [accountAmount_eq _ _ srcRoom]
    have debit := update.1
    rw [← readU64LE_toNat, ← readU64LE_toNat sr.buffer] at debit
    exact debit.trans (congrArg UInt64.toNat srcWord)
  · rw [accountAmount_eq _ _ (update.2.2.1 ▸ room)]
    have credit := update.2.1
    rw [← readU64LE_toNat, ← readU64LE_toNat sr.buffer] at credit
    exact credit.trans (congrArg (fun x : U64 => x.toNat + (m.getReg 2).toNat) dstWord)

end FlatTransfer
end Svm.Examples.PToken
