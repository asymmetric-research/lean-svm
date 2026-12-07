import Svm.Proof.Exec.Context
import Svm.Spec.Syscall.Table

/-!
# Syscalls keep account-table properties

One `derive_inv` per syscall-level program, in definition order.  The
hand-written lemmas are the primitives that write the state.
-/

namespace Svm

instance : TxnOf SysState := ⟨(·.ctx.txn)⟩

end Svm

-- Ctx
namespace Svm
namespace Sys
derive_inv charge
derive_inv chargeMemOp
derive_inv setR0
derive_inv getCtx

/-- A change to the instruction context that leaves the account table
alone. -/
@[inv] theorem modifyCtx_inv {P : TxnCtx → Prop} (hP : CtxInv W P) (f : InvokeCtx → InvokeCtx)
    (h : ∀ c, (f c).txn.accounts = c.txn.accounts) (hk : ∀ c, (f c).txn.keys = c.txn.keys)
    (hst : ∀ c, (f c).txn.stack = c.txn.stack) : Keeps P (modifyCtx f) := by
  unfold modifyCtx
  apply Inv.modify
  intro s hs
  exact hP.frame s.ctx.txn (f s.ctx).txn (h s.ctx) (hk s.ctx) (hst s.ctx) hs

derive_inv getMem
derive_inv setMem
derive_inv checkAlign
derive_inv finishTranslate
derive_inv ld
derive_inv touchSt
derive_inv st
derive_inv sliceLd
derive_inv sliceSt
derive_inv translateMut
derive_inv readBytes
derive_inv readSlice
derive_inv writeBytes
derive_inv writeSlice
derive_inv readSliceDescs
derive_inv readDescBytes
end Sys
end Svm

-- Util
namespace Svm.Sys
derive_inv abort
derive_inv translateString
derive_inv panic
derive_inv log
derive_inv log64
derive_inv logComputeUnits
derive_inv logPubkey
derive_inv logData
derive_inv allocFree
derive_inv memmoveCore
derive_inv memmove
derive_inv memcpy
derive_inv memcmp
derive_inv memset
end Svm.Sys

-- Hash
namespace Svm.Sys
derive_inv hashSyscall
derive_inv sha256
derive_inv keccak256
derive_inv sha512
end Svm.Sys

-- Secp256k1
namespace Svm.Sys
derive_inv secp256k1Recover
end Svm.Sys

-- Curve
namespace Svm.Sys
derive_inv curveGroup
derive_inv writeCurveResult
derive_inv readCurveBytes
derive_inv curveValidatePoint
derive_inv curveGroupOp
derive_inv curveMultiscalarMul
derive_inv curveDecompress
derive_inv curvePairingMap
end Svm.Sys

-- AltBn128
namespace Svm.Sys
namespace Bn
end Bn
derive_inv bnSyscall
derive_inv altBn128GroupOp
derive_inv altBn128Compression

end Svm.Sys

-- Poseidon
namespace Svm.Sys
derive_inv poseidon
end Svm.Sys

-- BigModExp
namespace Svm.Sys
namespace BigModExp
end BigModExp
derive_inv bigModExp
end Svm.Sys

-- Runtime
namespace Svm.Sys
derive_inv sysvarOut
derive_inv getClock
derive_inv getEpochSchedule
derive_inv getRent
derive_inv getLastRestartSlot
derive_inv getEpochRewards
derive_inv getEpochStake
derive_inv getSysvar
derive_inv getStackHeight
derive_inv getProcessedSiblingInstruction
derive_inv getReturnData
derive_inv setReturnData
end Svm.Sys

-- Pda
namespace Svm
namespace Sys
derive_inv translatePdaInputs
derive_inv createProgramAddress
derive_inv tryFindProgramAddress
end Sys
end Svm

