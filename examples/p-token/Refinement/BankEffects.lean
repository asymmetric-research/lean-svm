import Refinement.Funds
import Refinement.AccountFrame

/-! Numerical effects at the two participating bank keys, and a byte-for-byte
frame for other writable arguments. Each position resolves to a physical
transaction slot before the proof compares accounts. -/
set_option autoImplicit false
namespace Svm.Examples.PToken.Pinned
open Svm.VMRefinement
open ProofVM.Abi
open ProofVM.Examples.PToken.Any (FundsInstruction)

abbrev openingAccount (bank : SlotBank) (key : Pubkey) := (bank.account key).getD emptyAccount

/-- Both endpoints and any bystander can be read with the same rule.
Opening data is the account's actual data at its bank address. Commit stores
the resulting account or deletes it when its lamports reach zero. -/
structure StoredArgument (before after : SlotBank) (key : Pubkey) (b out : ByteArray)
    (ptr : Nat) (now : Account) : Prop where
  stored : after.account key = now.stored?
  openingData : FieldSlice b (ptr+88) (openingAccount before key).data
  closingData : FieldSlice out (ptr+88) now.data
  size : now.data.size = (openingAccount before key).data.size
  owner : now.owner = (openingAccount before key).owner
  executable : now.executable = (openingAccount before key).executable

theorem stored_argument {b : SlotBank} {a : Admitted} {tx : Txn} {o : TxnOutcome} {ix : CompiledInstr}
    {sr : Serialized} {out : ByteArray} {op : FundsInstruction} {amount : ProofVM.U64}
    (admitted : admitTxn b.toBank tx = .ok a) :
    let instr := tx.instrInfo a.writable ix
    let t := (a.instructionContext tx o.feePayerLamports).bpfTopLevel instr 0
    SerializedInput t sr instr → Effects op sr.buffer out amount →
    (∀ i x, t.instrAccount? instr i = some x → x.data.size ≤ maxPermittedDataLength) →
    BoundedSlots instr → ∀ i, i < instr.accounts.size → BankArgument b (b.commitAccounts tx.numSignatures o) a tx ix t sr.buffer out i →
    ∀ key, a.keys[slotAt instr i]? = some key → a.writable[slotAt instr i]? = some true →
    ∃ now, StoredArgument b (b.commitAccounts tx.numSignatures o) key sr.buffer out (ProofVM.Abi.account sr.buffer i) now ∧
      (op.dataOnly sr.buffer → now.lamports =
        (if slotAt instr i = 0 then o.feePayerLamports else (openingAccount b key).lamports) % 2^64) ∧
      (slotAt instr i ≠ slotAt instr 0 → slotAt instr i ≠ slotAt instr op.lastEndpoint →
       now.data = (openingAccount b key).data ∧ now.lamports =
         (if slotAt instr i = 0 then o.feePayerLamports else (openingAccount b key).lamports) % 2^64) := by
  intro instr t layout effects sizes bounded i hi arg key atKey write
  obtain ⟨key', original, flags, hk, atAccount, fields, _, _, _, result⟩ := arg
  obtain rfl := Option.some.inj (hk.symm.trans atKey)
  obtain ⟨now, r, closing, stored⟩ := result write
  have pre := Admitted.writable_start admitted o.feePayerLamports instr 0 hk write
  have orig := Option.some.inj (atAccount.symm.trans pre)
  have data : original.data = (openingAccount b key').data := by rw [orig]; split <;> rfl
  have owner : original.owner = (openingAccount b key').owner := by rw [orig]; split <;> rfl
  have exec : original.executable = (openingAccount b key').executable := by rw [orig]; split <;> rfl
  have lamports : original.lamports =
      (if slotAt instr i = 0 then o.feePayerLamports else (openingAccount b key').lamports) := by
    rw [orig]; split <;> rfl
  have including : t.instrAccount? instr i = some original := by
    unfold TxnCtx.instrAccount?
    rw [getElem?_pos instr.accounts i hi, ← getElem!_pos instr.accounts i hi]
    exact atAccount
  have small := Nat.lt_of_le_of_lt (sizes _ _ including) (by decide : maxPermittedDataLength < 2^64)
  have ends : op.lastEndpoint < numAccounts sr.buffer := effects.endpoints
  have pos : i < numAccounts sr.buffer := layout.count ▸ hi
  obtain ⟨keptOwner, keptSize⟩ := framed_header effects.frame layout.well ends pos fields small r
  refine ⟨now, ⟨stored, data ▸ fields.data, closing, keptSize.trans (congrArg ByteArray.size data),
    keptOwner.trans owner, r.executable.trans exec⟩, ?_, ?_⟩
  · intro plain
    have equal : ProofVM.fieldAt out (ProofVM.Abi.account sr.buffer i+72) 8 = BitVec.ofNat 64 original.lamports :=
      (effects.lamports plain i pos).trans fields.lamports
    rw [r.lamports, Deserialize.u64At, ← fieldNat (by decide), equal, BitVec.toNat_ofNat, lamports]
  intro notFirst notLast
  have first : 0 < instr.accounts.size := by rw [← layout.count]; omega
  have last : op.lastEndpoint < instr.accounts.size := layout.count ▸ ends
  have kept := framed_bystander effects.frame layout.well ends pos
    (fun h => notFirst ((layout.aliases bounded first hi).mp h).symm)
    (fun h => notLast ((layout.aliases bounded last hi).mp h).symm) fields small r
  exact ⟨kept.1.trans data, by rw [kept.2, lamports]⟩

/-- The two fields are respectively source/destination for transfers,
supply/holder for minting, and holder/supply for burning. -/
def balanceOffsets : FundsInstruction → Nat × Nat
  | .transfer | .transferChecked => (64, 64)
  | .mintTo | .mintToChecked => (36, 64)
  | .burn | .burnChecked => (64, 36)

def BalanceEffect (op : FundsInstruction) (same : Prop) (first last first' last' amount : Nat) : Prop :=
  match op with
  | .transfer | .transferChecked =>
    amount ≤ first ∧ (same → first' = first) ∧
      (¬ same → first + last < 2^64 → first' + amount = first ∧ last' = last + amount)
  | .mintTo | .mintToChecked => last ≤ first → last' = last + amount ∧ first' = first + amount
  | .burn | .burnChecked => first ≤ last → first' + amount = first ∧ last' + amount = last

private theorem balances {op : FundsInstruction} {b out : ByteArray} {amount : ProofVM.U64}
    (effects : Effects op b out amount) :
    let l := ProofVM.Abi.account b 0
    let r := ProofVM.Abi.account b op.lastEndpoint
    let x := (balanceOffsets op).1
    let y := (balanceOffsets op).2
    BalanceEffect op (r = l) (loadLE b (l+88+x) 8) (loadLE b (r+88+y) 8)
      (loadLE out (l+88+x) 8) (loadLE out (r+88+y) 8) amount.toNat := by
  cases op <;> simp only [balanceOffsets, FundsInstruction.lastEndpoint, BalanceEffect]
  all_goals simp only [← fieldNat (b := b) (by decide : 8 ≤ 8), ← fieldNat (b := out) (by decide : 8 ≤ 8)]
  all_goals first
    | (obtain ⟨funded, same, move⟩ := effects.amounts.2; exact ⟨funded, fun eq => congrArg BitVec.toNat (same eq), move⟩)
    | exact effects.amounts.2

/-- Read the natural-number equations directly on two bank account payloads.
The proof uses the original positions to interpret the closing buffer. -/
theorem bank_balances {op : FundsInstruction} {sr : Serialized} {t : TxnCtx} {instr : InstrInfo}
    {out : ByteArray} {amount : ProofVM.U64} (layout : SerializedInput t sr instr) (bounded : BoundedSlots instr)
    (effects : Effects op sr.buffer out amount) {b after : SlotBank} {left right : Pubkey} {l r : Account}
    (first : StoredArgument b after left sr.buffer out (ProofVM.Abi.account sr.buffer 0) l)
    (last : StoredArgument b after right sr.buffer out (ProofVM.Abi.account sr.buffer op.lastEndpoint) r)
    (keys : (slotAt instr op.lastEndpoint = slotAt instr 0) ↔ right = left)
    (fitsL : (balanceOffsets op).1 + 8 ≤ (openingAccount b left).data.size)
    (fitsR : (balanceOffsets op).2 + 8 ≤ (openingAccount b right).data.size) :
    BalanceEffect op (right = left)
      (loadLE (openingAccount b left).data (balanceOffsets op).1 8) (loadLE (openingAccount b right).data (balanceOffsets op).2 8)
      (loadLE l.data (balanceOffsets op).1 8) (loadLE r.data (balanceOffsets op).2 8) amount.toNat := by
  have ends : op.lastEndpoint < numAccounts sr.buffer := effects.endpoints
  have lastPos : op.lastEndpoint < instr.accounts.size := layout.count ▸ ends
  have firstPos : 0 < instr.accounts.size := by omega
  have alias := (layout.aliases bounded lastPos firstPos).trans keys
  have read {buf data : ByteArray} {ptr off : Nat} (slice : FieldSlice buf ptr data) (fits : off+8 ≤ data.size) :
      loadLE buf (ptr+off) 8 = loadLE data off 8 := by
    rw [← fieldNat (by decide), slice off 8 fits, fieldNat (by decide)]
  have eq := balances effects
  dsimp only at eq
  rwa [propext alias, read first.openingData fitsL, read last.openingData fitsR,
    read first.closingData (first.size ▸ fitsL), read last.closingData (last.size ▸ fitsR)] at eq

/-- The six exact balance equations on a successful single-instruction bank
commit. Writable endpoints may be the same key. The two room conditions
only ask that the observed token amount or mint supply is in the payload. -/
theorem committed_balances {op : FundsInstruction} {b : SlotBank} {tx : Txn} {o : TxnOutcome} {a : Admitted}
    {ix : CompiledInstr} {program : Pubkey}
    (ran : executeTxn b.toBank tx = o) (ok : o.error = none) (modeled : o.unmodelled = none)
    (admitted : admitTxn b.toBank tx = .ok a) (single : tx.instrs = #[ix]) :
    let t := a.instructionContext tx o.feePayerLamports
    let env := a.executionEnv b.toBank t.accounts
    let instr := tx.instrInfo a.writable ix
    let i := slotAt instr 0
    let j := slotAt instr op.lastEndpoint
    let offsets := balanceOffsets op
    t.programKey? instr = some program → env.bpfTarget? (t.topLevelContext instr 0) instr = some (ready, false) →
    Call env (t.bpfTopLevel instr 0) instr op →
    ∀ left right, a.keys[i]? = some left → a.keys[j]? = some right →
    a.writable[i]? = some true → a.writable[j]? = some true →
    offsets.1+8 ≤ (openingAccount b left).data.size → offsets.2+8 ≤ (openingAccount b right).data.size →
    ∃ (l r : Account), (b.commitAccounts tx.numSignatures o).account left = l.stored? ∧ (b.commitAccounts tx.numSignatures o).account right = r.stored? ∧
      BalanceEffect op (right = left) (loadLE (openingAccount b left).data offsets.1 8) (loadLE (openingAccount b right).data offsets.2 8)
        (loadLE l.data offsets.1 8) (loadLE r.data offsets.2 8) (loadLE ix.data 1 8) := by
  intro t env instr i j offsets prog selected call left right atL atR writeL writeR fitsL fitsR
  obtain ⟨sr, last, _, _, layout, effects, _, bounded, args⟩ := committed ran ok modeled admitted single prog selected call
  rw [← effects.output] at args
  have endpoint : op.lastEndpoint < instr.accounts.size := layout.count ▸ effects.endpoints
  have first : 0 < instr.accounts.size := by omega
  obtain ⟨l, leftRecord, _⟩ := stored_argument admitted layout effects call.accounts bounded 0 first (args _ first) left atL writeL
  obtain ⟨r, rightRecord, _⟩ := stored_argument admitted layout effects call.accounts bounded _ endpoint (args _ endpoint) right atR writeR
  have keys := slots_eq_iff_values_eq (admitTxn_facts admitted).nodup atR atL
  refine ⟨l, r, leftRecord.stored, rightRecord.stored, ?_⟩
  have eq := bank_balances layout bounded effects leftRecord rightRecord keys fitsL fitsR
  rwa [fieldNat (by decide : 8 ≤ 8)] at eq

private theorem account_eq {x y : Account} (data : x.data = y.data) (owner : x.owner = y.owner)
    (lamports : x.lamports = y.lamports) (exec : x.executable = y.executable) : x = y := by
  cases x; cases y; simp_all

/-- Any bank address other than the two participating keys and the fee payer
retains its entire account, including existence. This includes writable
accounts absent from the instruction as well as extra multisig signers. -/
theorem committed_frame {op : FundsInstruction} {b : SlotBank} {tx : Txn} {o : TxnOutcome} {a : Admitted}
    {ix : CompiledInstr} {program : Pubkey}
    (ran : executeTxn b.toBank tx = o) (ok : o.error = none) (modeled : o.unmodelled = none)
    (admitted : admitTxn b.toBank tx = .ok a) (single : tx.instrs = #[ix]) (live : b.Live) :
    let t := a.instructionContext tx o.feePayerLamports
    let env := a.executionEnv b.toBank t.accounts
    let instr := tx.instrInfo a.writable ix
    t.programKey? instr = some program → env.bpfTarget? (t.topLevelContext instr 0) instr = some (ready, false) →
    Call env (t.bpfTopLevel instr 0) instr op → ∀ key,
    a.keys[0]? ≠ some key → a.keys[slotAt instr 0]? ≠ some key →
    a.keys[slotAt instr op.lastEndpoint]? ≠ some key → (openingAccount b key).lamports < 2^64 →
    (b.commitAccounts tx.numSignatures o).account key = b.account key := by
  intro t env instr prog selected call key notPayer notFirst notLast word
  obtain ⟨sr, last, _, _, layout, effects, bank, bounded, args⟩ := committed ran ok modeled admitted single prog selected call
  by_cases loaded : key ∈ a.keys
  · obtain ⟨slot, atKey⟩ := Array.mem_iff_getElem?.mp loaded
    by_cases write : a.writable[slot]? = some true
    · have other : slot ≠ 0 := fun eq => notPayer (eq ▸ atKey)
      have result := bank.writable _ _ atKey write
      cases loc : AlignedInput.recordOffsets instr sr.preLens slot with
      | none =>
        rw [loc, Admitted.writable_start admitted _ _ _ atKey write, ite_eq_right other] at result
        exact result.trans (live.stored_get key)
      | some ptr =>
        obtain ⟨i, arg, _, _, pos, same, _, _, _⟩ := layout.origin bounded _ _ loc
        have hi := (Array.getElem?_eq_some_iff.mp pos).choose
        have atSlot : slotAt instr i = slot := by rw [slotAt, getBang_of_getElem? pos, same]
        have hk : a.keys[slotAt instr i]? = some key := atSlot ▸ atKey
        rw [← effects.output] at args
        obtain ⟨now, record, _, untouched⟩ := stored_argument admitted layout effects call.accounts bounded i hi
          (args i hi) key hk (atSlot ▸ write)
        obtain ⟨data, lamports⟩ := untouched (fun eq => notFirst (eq ▸ hk)) (fun eq => notLast (eq ▸ hk))
        rw [atSlot, ite_eq_right other, Nat.mod_eq_of_lt word] at lamports
        rw [record.stored, account_eq data record.owner lamports record.executable, live.stored_get]
    · exact bank.readonly _ _ atKey write
  · exact bank.unloaded key loaded

end Svm.Examples.PToken.Pinned
