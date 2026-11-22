import Svm.Proof.RegionStep
import Svm.Proof.Exec.Executor

/-! Region permissions along an actual sBPF run. Instructions and non-CPI
syscalls may change or grow bytes but not grant permissions. CPI may change
ownership; before the caller resumes its regions must reflect the new borrow. -/
namespace Svm

/-- Permission table at a VM boundary, relative to the current transaction
context (not its snapshot on entry). -/
def LiveRegions (ctx : InvokeCtx) (m : Memory) : Prop :=
  RegionsValid ctx.regions ctx.instr ctx.txn m.input

namespace Sys.RegionRun

private structure View where
  regions : Array RegionDesc
  instr : InstrInfo
  keys : Array Pubkey
  accounts : Array Account
  bits : Array Bool

private def view (s : SysState) : View :=
  ⟨s.ctx.regions, s.ctx.instr, s.ctx.txn.keys, s.ctx.txn.accounts, s.vm.mem.writePermissions⟩

private def Stable (v : View) (s : SysState) := view s = v

variable (v : View)

@[local inv] private theorem setMem_frame (m : Memory) (bits : m.writePermissions = v.bits) : Inv (Stable v) (setMem m) := by
  apply Inv.modify
  intro s hs
  obtain rfl := hs
  unfold Stable view
  congr 1

@[local inv] private theorem getMem_bind_frame {α} (f : Memory → SysM α)
    (h : ∀ m, m.writePermissions = v.bits → Inv (Stable v) (f m)) :
    Inv (Stable v) (getMem >>= f) :=
  ⟨fun s hs => (h _ (congrArg View.bits hs)).keep s hs⟩

@[local inv] private theorem modifyCtx_frame (f : InvokeCtx → InvokeCtx)
    (same : ∀ s : SysState, view {s with ctx := f s.ctx} = view s) :
    Inv (Stable v) (modifyCtx f) := ⟨fun s hs => (same s).trans hs⟩

private theorem bits_of_stable {v : View} {s : SysState} (hs : Stable v s) :
    s.vm.mem.writePermissions = v.bits := congrArg View.bits hs

-- Derive the frame for the ordinary syscall table from its state operations.
-- A memory update must discharge the permission-vector equality; there is
-- deliberately no unconditional rule for `setMem`.
open Lean in
local macro "region_frames " fs:ident,+ : command => do
  let cmds ← fs.getElems.mapM fun f => do
    let n := mkIdent (f.getId.appendAfter "_frame")
    `(@[local inv] private theorem $n (v : View) : inv_for% (Stable v) $f := by
        intros; unfold $f; inv_auto
        all_goals first
          | rfl
          | (simp only [Memory.growForWrite_permissions, Memory.setBytes_permissions, Memory.store_permissions]
             first | assumption | exact bits_of_stable ‹_›)
          | assumption)
  return ⟨mkNullNode cmds⟩

region_frames charge, chargeMemOp, setR0, getCtx, getMem, checkAlign, finishTranslate, ld, touchSt, st,
  sliceLd, sliceSt, translateMut, readBytes, readSlice, writeBytes, writeSlice
region_frames abort, translateString, panic, log, log64, logComputeUnits, logPubkey, logData, allocFree,
  memmoveCore, memmove, memcpy, memcmp, memset, hashSyscall, sha256, keccak256, sha512, secp256k1Recover
region_frames curveGroup, p256Enabled, p256Result, p256GroupOp, curveValidatePoint, blsGroupOp, curveGroupOp,
  curveMultiscalarMul, curveDecompress, curvePairingMap, bnSyscall, altBn128GroupOp, altBn128Compression,
  poseidon, bigModExp, sysvarOut, getClock, getEpochSchedule, getRent, getLastRestartSlot, getEpochRewards,
  getEpochStake, getSysvar, getStackHeight, getProcessedSiblingInstruction, getReturnData, setReturnData,
  translatePdaInputs, createProgramAddress, tryFindProgramAddress

private theorem live_of_stable {before after : SysState} (h : Stable (view before) after)
    (valid : LiveRegions before.ctx before.vm.mem) : LiveRegions after.ctx after.vm.mem := by
  have hd := congrArg View.regions h
  have hi := congrArg View.instr h
  have hk := congrArg View.keys h
  have ha := congrArg View.accounts h
  dsimp only [view] at hd hi hk ha
  intro j d r i desc region account writable
  rw [hd] at desc
  have hc := (RegionsValid.of_permissions valid (bits_of_stable h)) j d r i desc region account writable
  simpa only [hi, TxnCtx.canDataBeChanged, TxnCtx.instrAccount?, TxnCtx.programKey?, ha, hk] using hc

private def ReportedValid : Except (Halt SyscallErr) Unit → SysState → Prop
  | .error (.gap _), _ => True
  | _, s => LiveRegions s.ctx s.vm.mem

private theorem cpi_valid (abi : CpiAbi) (invoke : Invoker) (a b c d e : Nat) (s : SysState) :
    Wp (invokeSigned abi invoke a b c d e) s ReportedValid := by
  let pull (s : SysState) := {s with ctx.txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem}
  let push (s : SysState) := {s with vm.toMachine := s.vm.setMem (pushAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem)}
  let core := invokeSignedCore abi invoke a b c d e
  let recover : Halt SyscallErr → SysM Unit
    | .gap g => throw (.gap g)
    | .failed err => do modify push; fail err
  change Wp (do modify pull; tryCatch core recover; modify push) s ReportedValid
  apply Wp.bind.mpr
  change Wp (do tryCatch core recover; modify push) (pull s) ReportedValid
  rw [Wp.bind, Wp.tryCatch]
  apply Wp.mono (Φ := fun _ _ => True) (by trivial)
  intro res last _
  cases res with
  | ok => exact pushAccounts_regionsValid _ _ _ _
  | error err =>
    cases err with
    | gap => trivial
    | failed => exact pushAccounts_regionsValid _ _ _ _

theorem table_valid {invoke : Invoker} {sc : String × Syscall} (member : sc ∈ table invoke)
    (a b c d e : Nat) (s : SysState) (valid : LiveRegions s.ctx s.vm.mem) :
    Wp (sc.2 a b c d e) s ReportedValid := by
  suffices (Inv (Stable (view s)) (sc.2 a b c d e)) ∨ Wp (sc.2 a b c d e) s ReportedValid by
    rcases this with frame | result
    · have h := live_of_stable (frame.keep s rfl) valid
      unfold Wp ReportedValid
      repeat' split
      all_goals first | trivial | exact h
    · exact result
  unfold table at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with member | member
  all_goals try subst member
  all_goals first | (left; inv_leaf) | exact Or.inr (cpi_valid _ _ _ _ _ _ _ _)

end Sys.RegionRun

/-- A modelling gap stops execution; no VM instruction can use its state. -/
private def syscallRegions : SyscallResult InvokeCtx → Prop
  | .ok s c | .error _ s c => LiveRegions c s.mem
  | .gap .. => True

private theorem handler_regionsValid (f : FeatureSet) (cfg : MemCfg) (invoke : Invoker)
    (key : U32) (s : VmState) (ctx : InvokeCtx) (h : LiveRegions ctx s.mem) :
    syscallRegions (syscallHandler f cfg invoke key s ctx) := by
  unfold syscallHandler
  split
  · exact h
  split
  · trivial
  rename_i sc found
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp found
  have mem := List.mem_of_find?_eq_some hp
  have hv := Sys.RegionRun.table_valid mem (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
    (s.getReg 4).toNat (s.getReg 5).toNat ⟨s, ctx, cfg⟩ h
  change Sys.RegionRun.ReportedValid (Sys.invoke p.2 ⟨s, ctx, cfg⟩).1 (Sys.invoke p.2 ⟨s, ctx, cfg⟩).2 at hv
  split
  rename_i res st he
  rw [he] at hv
  split <;> simp_all [syscallRegions, Sys.RegionRun.ReportedValid]

def Outcome.RegionsValid : Outcome InvokeCtx → Prop
  | .exit s c | .fault _ s c => LiveRegions c s.mem
  | .gap .. => True

private theorem runFuel_valid (p : Program) (handler : SyscallHandler InvokeCtx)
    (keeps : ∀ key s ctx, LiveRegions ctx s.mem → syscallRegions (handler key s ctx))
    (fuel : Nat) (s : VmState) (ctx : InvokeCtx) (h : LiveRegions ctx s.mem) :
    (runFuel p handler fuel s ctx).RegionsValid := by
  induction fuel generalizing s ctx with
  | zero => exact h
  | succ n ih =>
    have hs := RegionsValid.of_permissions h (step_permissions p s)
    unfold runFuel
    split
    all_goals rename_i he
    all_goals rw [he] at hs
    · exact ih _ _ hs
    · exact hs
    · exact hs
    · rename_i key after
      have hv := keeps key after ctx hs
      split
      all_goals rename_i hh
      all_goals rw [hh] at hv
      · exact ih _ _ hv
      · exact hv
      · trivial

-- The loop uses the handler's contract; do not reduce the syscall table
-- when instantiating the abstract handler in that contract.
attribute [local irreducible] syscallHandler runFuel syscallRegions Outcome.RegionsValid

/-- The concrete interpreter, including both invoke-signed syscalls, keeps
account write permissions sound on every resumable step and on exit/fault.
No hypotheses on callee behaviour or feature gates are required. -/
theorem runFuel_regionsValid (p : Program) (f : FeatureSet) (cfg : MemCfg) (invoke : Invoker)
    (fuel : Nat) (s : VmState) (ctx : InvokeCtx) (h : LiveRegions ctx s.mem) :
    (runFuel p (syscallHandler f cfg invoke) fuel s ctx).RegionsValid :=
  runFuel_valid p (syscallHandler f cfg invoke) (handler_regionsValid f cfg invoke) fuel s ctx h

end Svm
