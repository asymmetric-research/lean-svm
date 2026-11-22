import Svm.Spec.Runtime.Borrowed
import Svm.Spec.Gap

/-!
# Native program steps

The state, monad and account helpers shared by the vote program and the
upgradeable loader.  Both run against Firedancer's instruction context,
charge compute units, and stop at points the model does not cover.  The
system program has its own, smaller monad.
-/

namespace Svm.Native

/-- Accounts and compute units reached before success or failure. -/
structure St where
  txn : TxnCtx
  cu : Nat

abbrev M := ExceptT (Halt InstrError) (StateM St)

abbrev fail {α} (e : InstrError) : M α := throw (.failed e)

/-- A point the model does not cover. -/
def gap (what : Gap) : M α := throw (.gap what)

def liftE (x : Except InstrError α) : M α :=
  match x with
  | .ok a => pure a
  | .error e => fail e

def charge (n : Nat) : M Unit := do
  let s ← get
  if n > s.cu then
    set { s with cu := 0 }
    fail .computationalBudgetExceeded
  set { s with cu := s.cu - n }

def upd (f : TxnCtx → Except InstrError TxnCtx) : M Unit := do
  match f (← get).txn with
  | .ok t => modify fun s => { s with txn := t }
  | .error e => fail e

section
variable (instr : InstrInfo)

/-- Firedancer `fd_exec_instr_ctx_get_key_of_account_at_index`. -/
def keyAt (i : Nat) : M Pubkey := do
  let some ia := instr.accounts[i]? | fail .missingAccount
  let some k := (← get).txn.keys[ia.indexInTxn]? | fail .missingAccount
  return k

def acctAt (i : Nat) : M Account := do
  let some (_, a) := (← get).txn.instrAcct? instr i | fail .missingAccount
  return a

/-- Firedancer `fd_exec_instr_ctx_check_num_insn_accounts`. -/
def requireAccts (n : Nat) : M Unit := do
  if instr.accounts.size < n then fail .missingAccount

end

end Svm.Native
