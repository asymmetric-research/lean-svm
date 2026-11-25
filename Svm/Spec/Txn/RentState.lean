import Svm.Spec.Txn.Error
import Svm.Spec.Program.System

/-!
# Rent states

SIMD-0084 stopped rent collection, not rent-exemption checks.
Under the original transition rule an account must not *become* rent paying:
a transaction may leave an account empty, rent exempt, or - if it already
was rent paying - with the same size and no more lamports.

Models: Firedancer `get_account_rent_state`,
`fd_executor_rent_transition_allowed`,
`fd_executor_check_static_account_rent_state_transition`
(`src/flamenco/runtime/fd_executor.c`).
Agave: `svm-rent-calculator` (`RentState`, `transition_allowed`).
-/

namespace Svm

inductive RentState where
  | uninitialized
  | rentPaying (lamports dataSize : Nat)
  | rentExempt
  deriving DecidableEq, Repr

/-- Firedancer `get_account_rent_state`. -/
def rentState (lamports dataSize minBalance : Nat) : RentState :=
  if lamports = 0 then .uninitialized
  else if lamports ≥ minBalance then .rentExempt
  else .rentPaying lamports dataSize

/-- SIMD-0392 (`get_pre_exec_account_rent_state`): with
`relax_post_exec_min_balance_check`, accounts that are rent paying before a
transaction count as rent exempt. -/
def preRentState (lamports dataSize minBalance : Nat) (relax : Bool) : RentState :=
  match rentState lamports dataSize minBalance with
  | .rentPaying .. => if relax then .rentExempt else rentState lamports dataSize minBalance
  | s => s

/-- Firedancer `get_post_exec_account_rent_state`.  `relaxed`: an account
that was rent exempt and did not lose lamports stays rent exempt even below
the minimum balance. -/
def postRentState (lamports dataSize minBalance : Nat) (pre : RentState) (preLamports : Nat)
    (relaxed : Bool) : RentState :=
  if relaxed && lamports ≠ 0 && lamports < minBalance && lamports ≥ preLamports
      && pre = .rentExempt then .rentExempt
  else rentState lamports dataSize minBalance

/-- Firedancer `fd_executor_rent_transition_allowed`. -/
def rentTransitionAllowed (pre post : RentState) : Bool :=
  match post, pre with
  | .uninitialized, _ | .rentExempt, _ => true
  | .rentPaying l s, .rentPaying l' s' => s = s' && l ≤ l'
  | .rentPaying .., _ => false

/-- Firedancer `fd_executor_check_static_account_rent_state_transition`:
an account whose size does not change goes from `pre` to `post` lamports. -/
def staticRentTransitionAllowed (rent : RentSysvar) (pre post dataSize : Nat) (relax : Bool) :
    Bool :=
  let minBalance := rentExemptMinimum rent dataSize
  let preState := preRentState pre dataSize minBalance relax
  rentTransitionAllowed preState (postRentState post dataSize minBalance preState pre relax)

end Svm
