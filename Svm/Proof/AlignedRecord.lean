import Svm.Spec.Runtime.Deserialize

/-! Record boundaries and single-step execution for the aligned account ABI. -/
namespace Svm.AlignedInput

/-- Start of the record following a fresh aligned account. -/
def nextRecord (start dataLen : Nat) : Nat :=
  start + 88 + dataLen + (maxPermittedDataIncrease +
    (Serialize.alignUp dataLen bpfAlignOfU128 - dataLen)) + 8

end Svm.AlignedInput

namespace Svm.AlignedOutput
open Deserialize

/-- Execute a stateful loader action, retaining the exact state on success. -/
def Runs (x : M α) (t : TxnCtx) (v : α) (t' : TxnCtx) : Prop := x.run t = (.ok v, t')

theorem run_bind (x : M α) (f : α → M β) (t : TxnCtx) :
    (x >>= f).run t = match x.run t with
      | (.ok v, t') => (f v).run t'
      | (.error e, t') => (.error e, t') := by
  rw [ExceptT.run_bind]
  simp only [bind, StateT.bind]
  cases h : x.run t with
  | mk v st => cases v <;> rfl

theorem run_pure (x : α) (t : TxnCtx) : (pure x : M α).run t = (.ok x, t) := rfl
theorem run_get (t : TxnCtx) : (get : M TxnCtx).run t = (.ok t, t) := rfl

theorem run_acct {t : TxnCtx} {i idx : Nat} {a : Account} {instr : InstrInfo}
    (look : t.instrAcct? instr i = some (idx, a)) : (acctOf instr i).run t = (.ok a, t) := by
  simp only [acctOf, run_bind, run_get, look, run_pure]

def payload (buf : ByteArray) (start len : Nat) := buf.extract (start+88) (start+88+len)

/-- A repeated position observes the first write. It neither reads the
marker or any purported second header nor invokes an account setter. -/
theorem duplicate {cfg : SerializeCfg} {instr : InstrInfo} {i start : Nat} {seen : Array Nat}
    (pre : Array Nat) (buf : ByteArray) (t : TxnCtx)
    (alias : seen.contains (instr.accounts[i]!.indexInTxn) = true) :
    Runs (abiV1Step cfg instr pre buf i (start, seen)) t (.yield (start+8, seen)) t := by
  simp only [Runs, abiV1Step, ← Array.getElem!_eq_getD, alias, ite_true, run_pure]

end Svm.AlignedOutput
