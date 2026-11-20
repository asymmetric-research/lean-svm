import Svm.Proof.BpfWriteback
import Svm.Proof.ProgramAccounts
import Svm.Proof.Memory

/-! A bank lookup after one fully modeled BPF instruction. The proof follows
transaction admission, the selected loader, the actual VM exit, writeback
and commit. The VM program may invoke other programs before it returns. -/

namespace Svm

/-- In-bounds words in a committed payload are the words at the corresponding
record offset in the VM output, including when the loader resized the account. -/
theorem AlignedOutput.RecordResult.read {buf : ByteArray} {start : Nat} {old now : Account}
    (h : AlignedOutput.RecordResult buf start old now) {off n : Nat} (room : off+n ≤ now.data.size) :
    loadLE now.data off n = loadLE buf (start+88+off) n := by
  rw [h.data] at room ⊢
  exact loadLE_extract _ _ _ _ _ room

/-- Projection from the actual writeback buffer to bank addresses. An absent
record describes a slot outside this instruction. The base account values
are those immediately before deserialization, including any earlier CPI. -/
structure BankReadback (before after : SlotBank) (a : Admitted) (base : TxnCtx)
    (out : ByteArray) (offset : Nat → Option Nat) : Prop where
  writable : ∀ (i : Nat) (key : Pubkey), a.keys[i]? = some key → a.writable[i]? = some true →
    match offset i with
    | some start => ∃ old now, base.accounts[i]? = some old ∧ AlignedOutput.RecordResult out start old now ∧
        after.account key = now.stored?
    | none => after.account key = ((base.accounts[i]?).map Account.stored?).getD (before.account key)
  readonly : ∀ (i : Nat) (key : Pubkey), a.keys[i]? = some key → a.writable[i]? ≠ some true → after.account key = before.account key
  unloaded : ∀ key, key ∉ a.keys → after.account key = before.account key

theorem BankReadback.of_accounts {before after : SlotBank} {a : Admitted} {base initial : TxnCtx}
    {out : ByteArray} {offset : Nat → Option Nat} (h : BankReadback before after a base out offset)
    (accounts : base.accounts = initial.accounts) : BankReadback before after a initial out offset := by
  refine ⟨?_, h.readonly, h.unloaded⟩
  intro i key pos write
  have result := h.writable i key pos write
  cases loc : offset i <;> simpa only [accounts, loc] using result

theorem Admitted.Successful.commit_records {b : SlotBank} {tx : Txn} {o : TxnOutcome} {a : Admitted}
    (success : a.Successful b.toBank tx o) (admitted : admitTxn b.toBank tx = .ok a) (ok : o.error = none)
    {base final : TxnCtx} {out : ByteArray} {offset : Nat → Option Nat}
    (tables : o.after = final.accounts) (readback : AlignedOutput.Readback base final out offset) :
    BankReadback b (b.commitAccounts tx.numSignatures o) a base out offset := by
  have commitAt {i : Nat} {key : Pubkey} (hk : a.keys[i]? = some key) :=
    b.commit_success_at tx o success.executed ok (success.keys ▸ admitted_keys_nodup admitted) (success.keys ▸ hk)
  constructor
  · intro i key hk write
    have value := readback.slot i
    have bank := commitAt hk
    simp only [TxnOutcome.storedAt, success.writable, write, tables] at bank
    cases pos : offset i with
    | none =>
      rw [pos] at value
      rw [value] at bank
      cases h : base.accounts[i]? <;> simpa only [h, Option.map_none, Option.map_some, Option.getD_none,
        Option.getD_some] using bank
    | some start =>
      rw [pos] at value
      obtain ⟨old, now, atOld, atNow, fields⟩ := value
      exact ⟨old, now, atOld, fields, by simpa only [atNow] using bank⟩
  · intro i key hk read
    have bank := commitAt hk
    cases ha : o.after[i]? <;> cases hw : a.writable[i]? with
    | none => simpa [TxnOutcome.storedAt, success.writable, hw, ha] using bank
    | some w =>
      cases w with
      | false => simpa [TxnOutcome.storedAt, success.writable, hw, ha] using bank
      | true => exact (read hw).elim
  · intro key absent
    exact SlotBank.commitAccounts_account b tx.numSignatures o key (success.keys ▸ absent)

/-- Every successful, fully modeled, single-instruction transaction calling
the selected BPF image has a bank writeback from that exact program's run. -/
theorem BpfRun.committed_slots {b : SlotBank} {tx : Txn} {o : TxnOutcome} {a : Admitted}
    {ix : CompiledInstr} {key : Pubkey} {rp : ReadyProgram}
    (ran : executeTxn b.toBank tx = o) (ok : o.error = none) (modeled : o.unmodelled = none)
    (admitted : admitTxn b.toBank tx = .ok a) (single : tx.instrs = #[ix])
    (flat : b.features.active .virtual_address_space_adjustments = false) :
    let t := a.instructionContext tx o.feePayerLamports
    let env := a.executionEnv b.toBank t.accounts
    let instr := tx.instrInfo a.writable ix
    t.programKey? instr = some key →
    env.bpfTarget? (t.topLevelContext instr 0) instr = some (rp, false) →
    ∃ sr last ctx,
      Returned (executeInstrN (maxInstructionStackDepth-1) env) env (t.bpfTopLevel instr 0) instr
        a.budget.unitLimit rp false sr last ctx ∧
      BankReadback b (b.commitAccounts tx.numSignatures o) a (pullAccounts sr.regions instr ctx.txn last.mem)
        (sr.bufferAfter last.mem.input) (AlignedInput.recordOffsets instr sr.preLens) := by
  intro t env instr program selected
  obtain ⟨a', hadmit, success⟩ := executeTxn_success ran ok
  obtain rfl := Except.ok.inj (hadmit.symm.trans admitted)
  have top := success.single_ok modeled single
  obtain ⟨good, accounts⟩ := bpf_of_topLevel_ok (t := t) (env := env) (index := 0) (cu := a'.budget.unitLimit)
    rfl program (show 0 < maxInstructionTraceLength by decide) selected top
  obtain ⟨sr, last, ctx, ret, records⟩ := slots_of_ok (env := env) flat good
  have table := (a'.execution_single b.toBank tx o.feePayerLamports ix single).1
  exact ⟨sr, last, ctx, ret, success.commit_records hadmit ok
    (success.after.trans ((congrArg TxnCtx.accounts table).trans accounts)) records⟩

end Svm
