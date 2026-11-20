import Svm.Spec

/-!
# Observable-equivalence contract

The definition of "the same result" used by every conformance test.  Two
implementations agree when their observables are equal.

Must match exactly: whether execution succeeded, and on success the result
register, the compute units left and (from milestone M4 on) the post-state
of every writable account and the return data.  A failed execution exposes
only that it failed and the compute units left; which fault occurred is
deliberately not part of the contract.

This file grows with the model.  Today it covers a bare VM run.
-/

namespace Svm.Conformance

inductive Status where
  | gap (reason : Gap)
  | ok
  | fault
  | verifyFail
  deriving DecidableEq, Repr

/-- Observable result of verifying and running one program. -/
structure VmObservable where
  status : Status
  /-- r0 on success, 0 otherwise. -/
  r0 : U64
  /-- Compute units left; 0 for a program that failed verification. -/
  cu : Nat
  deriving DecidableEq, Repr

def observe {σ : Type} (p : Program) (h : SyscallHandler σ) (s : VmState) (env : σ) :
    VmObservable :=
  match verify p with
  | .error _ => { status := .verifyFail, r0 := 0, cu := 0 }
  | .ok () =>
    match run p h s env with
    | .exit s' _ => { status := .ok, r0 := s'.getReg 0, cu := s'.cu }
    | .gap g _ _ => { status := .gap g, r0 := 0, cu := 0 }
    | .fault _ s' _ => { status := .fault, r0 := 0, cu := s'.cu }

end Svm.Conformance
