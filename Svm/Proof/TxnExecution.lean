import Svm.Proof.Access
import Svm.Proof.BankWrite
import Svm.Proof.Invocation

/-! Relate the transaction's actual account loading, privileges and instruction
loop to the account table accepted by a successful bank transaction. -/
namespace Svm

theorem Txn.instrInfo_writable (tx : Txn) (writable : Array Bool) (ix : CompiledInstr)
    {arg : InstrAccount} (member : arg ∈ (tx.instrInfo writable ix).accounts) :
    arg.isWritable = writable.getD arg.indexInTxn false := by
  obtain ⟨_, _, rfl⟩ := Array.mem_map.mp member
  rfl

/-- A signer's instruction privilege comes from its transaction slot. -/
theorem Txn.instrInfo_signer (tx : Txn) (writable : Array Bool) (ix : CompiledInstr)
    {arg : InstrAccount} (member : arg ∈ (tx.instrInfo writable ix).accounts) :
    arg.isSigner = tx.isSigner arg.indexInTxn := by
  obtain ⟨_, _, rfl⟩ := Array.mem_map.mp member
  rfl

theorem admitted_writable {bank : Bank} {tx : Txn} {a : Admitted} (admitted : admitTxn bank tx = .ok a) :
    a.writable = (Array.range a.keys.size).map (tx.isWritable a.keys) :=
  admitTxn_writable admitted

/-- A reserved key can never be written back by an admitted transaction. -/
theorem admitted_reserved {bank : Bank} {tx : Txn} {a : Admitted} (admitted : admitTxn bank tx = .ok a)
    {i : Nat} {key : Pubkey} (slot : a.keys[i]? = some key) (reserved : key ∈ reservedKeys) :
    a.writable[i]? = some false := by
  have room := (Array.getElem?_eq_some_iff.mp slot).choose
  rw [admitted_writable admitted]
  have atKey := (Array.getElem?_eq_some_iff.mp slot).choose_spec
  simp [room, Txn.isWritable, atKey, reserved]

/-- Values loaded by the runtime, at any named bank key. Only the fee payer
and the instructions sysvar have special preparation. -/
theorem Admitted.instructionContext_slot {a : Admitted} {bank : Bank} {tx : Txn}
    (admitted : admitTxn bank tx = .ok a) (fee : Nat) {i : Nat} {key : Pubkey} (slot : a.keys[i]? = some key) :
    (a.instructionContext tx fee).accounts[i]? = some
      (if key = Pubkey.sysvarInstructions then tx.instructionsSysvar a.keys a.writable
       else if i = 0 then {(bank.account key).getD emptyAccount with lamports := fee}
       else (bank.account key).getD emptyAccount) := by
  have old : a.before[i]? = some ((bank.account key).getD emptyAccount) := by
    rw [(admitTxn_ok admitted).2.1, Array.getElem?_map, slot, Option.map_some]
  let payer := {a.before[0]?.getD emptyAccount with lamports := fee}
  have paid : (a.before.set! 0 payer)[i]? = some (if i = 0 then {(bank.account key).getD emptyAccount with lamports := fee}
      else (bank.account key).getD emptyAccount) := by
    by_cases zero : i = 0
    · subst i
      have room := (Array.getElem?_eq_some_iff.mp old).choose
      simp [payer, Array.set!_eq_setIfInBounds, room, (Array.getElem?_eq_some_iff.mp old).choose_spec]
    · simp [Array.set!_eq_setIfInBounds, Ne.symm zero, zero, old]
  obtain ⟨room, keyAt⟩ := Array.getElem?_eq_some_iff.mp slot
  simp only [instructionContext, Array.getElem?_mapIdx]
  change ((a.before.set! 0 payer)[i]?).map _ = _
  rw [paid, Option.map_some, getElem!_pos a.keys i room, keyAt]

/-- The actual instruction loop, parameterized by the fee payer's balance
after admission. All other starting accounts come directly from the bank. -/
def Admitted.execution (a : Admitted) (bank : Bank) (tx : Txn) (feePayerLamports : Nat) :=
  let start := a.instructionContext tx feePayerLamports
  runInstructions (a.executionEnv bank start.accounts) tx a.writable start a.budget.unitLimit 0 tx.instrs.size

/-- Fee-payer balance used to prepare the instruction table if the
transaction succeeds. Computing it does not execute any instructions. -/
abbrev Admitted.feeBalance (a : Admitted) (bank : Bank) (tx : Txn) : Except TxnError Nat :=
  validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
    (min (tx.signatureFee + a.budget.priorityFee) (2^64-1))

/-- Facts about a successful transaction that the runtime supplies to a
program proof. Observations of modeling gaps are kept explicit. -/
structure Admitted.Successful (a : Admitted) (bank : Bank) (tx : Txn) (o : TxnOutcome) : Prop where
  executed : o.stage = .executed
  keys : o.keys = a.keys
  writable : o.writable = a.writable
  paid : a.feeBalance bank tx = .ok o.feePayerLamports
  after : o.after = (a.execution bank tx o.feePayerLamports).1.accounts
  units : o.computeUnitsLeft = (a.execution bank tx o.feePayerLamports).2.1
  modeled : o.unmodelled = (a.execution bank tx o.feePayerLamports).2.2.2
  noInstructionError : (a.execution bank tx o.feePayerLamports).2.2.1 = none

private theorem admitTxn_error {bank : Bank} {tx : Txn} {o : TxnOutcome} (rejected : admitTxn bank tx = .error o) :
    o.error.isSome = true := by
  unfold admitTxn at rejected
  simp only [] at rejected
  repeat' (split at rejected <;> first | contradiction | skip)
  all_goals cases rejected; rfl

private theorem executeAdmitted_success {bank : Bank} {tx : Txn} {a : Admitted} {o : TxnOutcome}
    (admitted : admitTxn bank tx = .ok a) (run : executeAdmitted bank tx a = o) (ok : o.error = none) :
    a.Successful bank tx o := by
  have base := (admitTxn_ok admitted).2.2.2.2
  unfold executeAdmitted at run
  simp only [] at run
  split at run
  · split at run <;> subst o <;> contradiction
  · rename_i fee paid
    have valid : validateFeePayer bank a.rent (a.before[0]?.getD emptyAccount)
        (min (tx.signatureFee + a.budget.priorityFee) (2^64-1)) = .ok fee := by
      split at paid <;> first | exact paid | contradiction
    split at run
    · subst o; contradiction
    · split at run
      · subst o; contradiction
      · split at run
        · subst o; contradiction
        · subst o
          exact ⟨rfl, by simp [base], by simp [base], valid, rfl, rfl, rfl, by assumption⟩

theorem executeTxn_success {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (run : executeTxn bank tx = o) (ok : o.error = none) :
    ∃ a, admitTxn bank tx = .ok a ∧ a.Successful bank tx o := by
  unfold executeTxn at run
  split at run
  · rename_i rejected error
    subst o
    have err := admitTxn_error error
    change rejected.error = none at ok
    simp [ok] at err
  · rename_i a admitted
    split at run
    · subst o; contradiction
    · subst o
      have h := executeAdmitted_success admitted rfl ok
      exact ⟨a, admitted, h.executed, rfl, h.writable, h.paid, h.after, h.units, h.modeled, h.noInstructionError⟩

/-- A single compiled instruction supplies the returned account table even
when a later rent check turns the transaction into a failure. -/
theorem Admitted.execution_single (a : Admitted) (bank : Bank) (tx : Txn) (fee : Nat) (ix : CompiledInstr)
    (single : tx.instrs = #[ix]) :
    let start := a.instructionContext tx fee
    let out := executeTopLevel (a.executionEnv bank start.accounts) start (tx.instrInfo a.writable ix) a.budget.unitLimit 0
    (a.execution bank tx fee).1 = out.txn ∧ (a.execution bank tx fee).2.1 = out.cu ∧
      (a.execution bank tx fee).2.2.2 = out.unmodelled := by
  simp only [execution, single, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
    runInstructions, List.getElem?_toArray, List.getElem?_cons_zero]
  split <;> simp_all

/-- A successful, fully modeled single-instruction transaction has an actual
successful instruction result. A modeling gap is a separate loop outcome. -/
theorem Admitted.Successful.single_ok {a : Admitted} {bank : Bank} {tx : Txn} {o : TxnOutcome}
    (h : a.Successful bank tx o) (modeled : o.unmodelled = none) {ix : CompiledInstr} (single : tx.instrs = #[ix]) :
    let t := a.instructionContext tx o.feePayerLamports
    (executeTopLevel (a.executionEnv bank t.accounts) t (tx.instrInfo a.writable ix) a.budget.unitLimit 0).result =
      .ok () := by
  have ok := h.noInstructionError
  have gap := h.modeled.symm.trans modeled
  simp only [Admitted.execution, single, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
    runInstructions, List.getElem?_toArray, List.getElem?_cons_zero] at ok gap
  split at ok <;> simp_all

end Svm
