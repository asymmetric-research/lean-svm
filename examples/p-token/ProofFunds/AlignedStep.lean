import Lean
import Svm.Spec.Runtime.Deserialize

/-! The ptoken branch's loader inlines its aligned record step inside the loop.
Give that same function the name used on main. The definitional equality below checks
the loop, its accumulator and its initial value against the original loader. -/
open Lean Meta Elab Term in
local elab "alignedRecordStep" : term => do
  let .defnInfo loader ← getConstInfo ``Svm.Deserialize.abiV1
    | throwError "expected the aligned deserializer definition"
  lambdaTelescope loader.value fun params body => do
    let some loop := body.find? (fun e => e.isAppOf ``ForIn.forIn && e.getAppArgs.back!.isLambda)
      | throwError "expected the account loop in the aligned deserializer"
    mkLambdaFVars params loop.getAppArgs.back!

namespace Svm.Deserialize

@[reducible] def abiV1Step : SerializeCfg → InstrInfo → Array Nat → ByteArray → Nat →
    Nat × Array Nat → M (ForInStep (Nat × Array Nat)) := alignedRecordStep

example (cfg : SerializeCfg) (ix : InstrInfo) (pre : Array Nat) (out : ByteArray) :
    abiV1 cfg ix pre out =
      (forIn [0:ix.accounts.size] (8, #[]) (abiV1Step cfg ix pre out) >>= fun _ => pure ()) := rfl

end Svm.Deserialize
