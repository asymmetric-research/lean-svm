import Svm.Proof.Exec.Cpi

/-!
# The invoke syscalls, and what syscalls leave alone

The description of the input regions and the instruction being executed
are fixed when a program starts; no syscall changes them (`_regs` lemmas).
They matter in two places of the invoke syscalls: the caller's changes are
handed to the callee through the account operations, which are given the
caller's instruction; and the account table is brought up to date with
memory, which reads the region table.  The invoke syscalls are therefore
shown to keep the conjunction: `P` of the transaction context, and the
region table and instruction unchanged.  The callee is a parameter: it is
assumed to keep `P`, which the executor shows by induction on the depth of
the instruction stack.
-/

namespace Svm.Sys

/-- The region table is `r` and the instruction is `i0`. -/
def FixedCtx (r : Array RegionDesc) (i0 : InstrInfo) : SysState → Prop :=
  fun s => s.ctx.regions = r ∧ s.ctx.instr = i0

variable (r : Array RegionDesc) (i0 : InstrInfo)

@[inv] theorem modifyCtx_regs (f : InvokeCtx → InvokeCtx) (h : ∀ c, (f c).regions = c.regions)
    (hi : ∀ c, (f c).instr = c.instr) : Inv (FixedCtx r i0) (modifyCtx f) := by
  unfold modifyCtx
  apply Inv.modify
  intro s hs
  exact ⟨(h s.ctx).trans hs.1, (hi s.ctx).trans hs.2⟩

derive_inv_for (FixedCtx r i0) regs charge
derive_inv_for (FixedCtx r i0) regs chargeMemOp
derive_inv_for (FixedCtx r i0) regs setR0
derive_inv_for (FixedCtx r i0) regs getCtx
derive_inv_for (FixedCtx r i0) regs getMem
derive_inv_for (FixedCtx r i0) regs setMem
derive_inv_for (FixedCtx r i0) regs checkAlign
derive_inv_for (FixedCtx r i0) regs finishTranslate
derive_inv_for (FixedCtx r i0) regs ld
derive_inv_for (FixedCtx r i0) regs touchSt
derive_inv_for (FixedCtx r i0) regs st
derive_inv_for (FixedCtx r i0) regs sliceLd
derive_inv_for (FixedCtx r i0) regs sliceSt
derive_inv_for (FixedCtx r i0) regs translateMut
derive_inv_for (FixedCtx r i0) regs readBytes
derive_inv_for (FixedCtx r i0) regs readSlice
derive_inv_for (FixedCtx r i0) regs writeBytes
derive_inv_for (FixedCtx r i0) regs writeSlice
derive_inv_for (FixedCtx r i0) regs abort
derive_inv_for (FixedCtx r i0) regs translateString
derive_inv_for (FixedCtx r i0) regs panic
derive_inv_for (FixedCtx r i0) regs log
derive_inv_for (FixedCtx r i0) regs log64
derive_inv_for (FixedCtx r i0) regs logComputeUnits
derive_inv_for (FixedCtx r i0) regs logPubkey
derive_inv_for (FixedCtx r i0) regs logData
derive_inv_for (FixedCtx r i0) regs allocFree
derive_inv_for (FixedCtx r i0) regs memmoveCore
derive_inv_for (FixedCtx r i0) regs memmove
derive_inv_for (FixedCtx r i0) regs memcpy
derive_inv_for (FixedCtx r i0) regs memcmp
derive_inv_for (FixedCtx r i0) regs memset
derive_inv_for (FixedCtx r i0) regs hashSyscall
derive_inv_for (FixedCtx r i0) regs sha256
derive_inv_for (FixedCtx r i0) regs keccak256
derive_inv_for (FixedCtx r i0) regs sha512
derive_inv_for (FixedCtx r i0) regs secp256k1Recover
derive_inv_for (FixedCtx r i0) regs curveGroup
derive_inv_for (FixedCtx r i0) regs p256Enabled
derive_inv_for (FixedCtx r i0) regs p256Result
derive_inv_for (FixedCtx r i0) regs p256GroupOp
derive_inv_for (FixedCtx r i0) regs curveValidatePoint
derive_inv_for (FixedCtx r i0) regs blsGroupOp
derive_inv_for (FixedCtx r i0) regs curveGroupOp
derive_inv_for (FixedCtx r i0) regs curveMultiscalarMul
derive_inv_for (FixedCtx r i0) regs curveDecompress
derive_inv_for (FixedCtx r i0) regs curvePairingMap
derive_inv_for (FixedCtx r i0) regs bnSyscall
derive_inv_for (FixedCtx r i0) regs altBn128GroupOp
derive_inv_for (FixedCtx r i0) regs altBn128Compression
derive_inv_for (FixedCtx r i0) regs poseidon
derive_inv_for (FixedCtx r i0) regs bigModExp
derive_inv_for (FixedCtx r i0) regs sysvarOut
derive_inv_for (FixedCtx r i0) regs getClock
derive_inv_for (FixedCtx r i0) regs getEpochSchedule
derive_inv_for (FixedCtx r i0) regs getRent
derive_inv_for (FixedCtx r i0) regs getLastRestartSlot
derive_inv_for (FixedCtx r i0) regs getEpochRewards
derive_inv_for (FixedCtx r i0) regs getEpochStake
derive_inv_for (FixedCtx r i0) regs getSysvar
derive_inv_for (FixedCtx r i0) regs getStackHeight
derive_inv_for (FixedCtx r i0) regs getProcessedSiblingInstruction
derive_inv_for (FixedCtx r i0) regs getReturnData
derive_inv_for (FixedCtx r i0) regs setReturnData
derive_inv_for (FixedCtx r i0) regs translatePdaInputs
derive_inv_for (FixedCtx r i0) regs createProgramAddress
derive_inv_for (FixedCtx r i0) regs tryFindProgramAddress
derive_inv_for (FixedCtx r i0) regs pubkeyOf
derive_inv_for (FixedCtx r i0) regs readPubkey
derive_inv_for (FixedCtx r i0) regs liftTxn
derive_inv_for (FixedCtx r i0) regs loadU64
derive_inv_for (FixedCtx r i0) regs storeU64
derive_inv_for (FixedCtx r i0) regs translateInstruction
derive_inv_for (FixedCtx r i0) regs translateSigners
derive_inv_for (FixedCtx r i0) regs readSerialized
derive_inv_for (FixedCtx r i0) regs writeSerialized
derive_inv_for (FixedCtx r i0) regs zeroSerialized
derive_inv_for (FixedCtx r i0) regs translateCallerAccount
derive_inv_for (FixedCtx r i0) regs translateAccounts
derive_inv_for (FixedCtx r i0) regs updateCalleeAccount
derive_inv_for (FixedCtx r i0) regs updateCallerAccount
derive_inv_for (FixedCtx r i0) regs updateCallerRegion

derive_inv_for (FixedCtx r i0) regs invokeSignedCore

variable {W : StoreRule} {P : TxnCtx → Prop} {r} {i0}

/-- No region of the table maps an account: the layout without
`virtual_address_space_adjustments`. -/
def NoAcct (r : Array RegionDesc) : Prop := ∀ d ∈ r, d.account = none

/-- `P` of the transaction context; the region table is `r` and the
instruction `i0`. -/
abbrev SyscallInv (P : TxnCtx → Prop) (r : Array RegionDesc) (i0 : InstrInfo) : SysState → Prop :=
  fun s => P (TxnOf.txn s) ∧ FixedCtx r i0 s

/-- After reading the instruction context, the rest may use what is known
of it. -/
@[inv] theorem bind_getCtx_J {β : Type} {f : InvokeCtx → SysM β}
    (hf : ∀ c, P c.txn → c.regions = r → c.instr = i0 → Inv (SyscallInv P r i0) (f c)) :
    Inv (SyscallInv P r i0) (getCtx >>= f) := by
  unfold getCtx
  simp only [bind_assoc, pure_bind]
  exact Inv.bind_get_and fun s hp hc => hf s.ctx hp hc.1 hc.2

@[inv] theorem liftTxn_setLamports_J (hP : CtxInv W P) (htop : Running P i0) {instr : InstrInfo}
    (he : instr = i0) (i l : Nat) : Inv (SyscallInv P r i0) (liftTxn (·.setLamports instr i l)) :=
  Inv.and (liftTxn_inv fun _ _ h h' => TxnCtx.setLamports_keep hP (he ▸ htop.onTop) h h')
    (liftTxn_regs r i0 _)

@[inv] theorem liftTxn_setDataFromSlice_J (hP : CtxInv W P) (htop : Running P i0) {instr : InstrInfo}
    (he : instr = i0) (i : Nat) (d : ByteArray) :
    Inv (SyscallInv P r i0) (liftTxn (·.setDataFromSlice instr i d)) :=
  Inv.and (liftTxn_inv fun _ _ h h' => TxnCtx.setDataFromSlice_keep hP (he ▸ htop.onTop) htop.notSystem h h')
    (liftTxn_regs r i0 _)

@[inv] theorem liftTxn_setDataLength_J (hP : CtxInv W P) (htop : Running P i0) {instr : InstrInfo}
    (he : instr = i0) (i n : Nat) : Inv (SyscallInv P r i0) (liftTxn (·.setDataLength instr i n)) :=
  Inv.and (liftTxn_inv fun _ _ h h' => TxnCtx.setDataLength_keep hP (he ▸ htop.onTop) htop.notSystem h h')
    (liftTxn_regs r i0 _)

@[inv] theorem liftTxn_setOwner_J (hP : CtxInv W P) (htop : Running P i0) {instr : InstrInfo}
    (he : instr = i0) (i : Nat) (o : Pubkey) : Inv (SyscallInv P r i0) (liftTxn (·.setOwner instr i o)) :=
  Inv.and (liftTxn_inv fun _ _ h h' => TxnCtx.setOwner_keep hP (he ▸ htop.onTop) h h')
    (liftTxn_regs r i0 _)

/-- Handing the caller's changes to the callee goes through the account
operations, for the caller's instruction. -/
@[inv] theorem updateCalleeAccount_J (hP : CtxInv W P) (htop : Running P i0) (ca : CallerAccount) :
    Inv (SyscallInv P r i0) (updateCalleeAccount ca) := by
  unfold updateCalleeAccount
  inv_auto

theorem invokeSignedCore_J (hP : CtxInv W P) (htop : Running P i0) {invoke : Invoker}
    (hinv : InvokerKeeps P invoke) (abi : CpiAbi) (instrVa infosVa infoCnt seedsVa seedsCnt : Nat) :
    Inv (SyscallInv P r i0) (invokeSignedCore abi invoke instrVa infosVa infoCnt seedsVa seedsCnt) := by
  unfold invokeSignedCore
  inv_auto
  -- What is left is the state after the callee returned.
  rename_i s hs hc
  exact ⟨hinv _ _ _ (hP.frame s.ctx.txn _ rfl rfl rfl hs), hc⟩

theorem invokeSigned_inv (hP : CtxInv W P) (htop : Running P i0) {invoke : Invoker}
    (hinv : InvokerKeeps P invoke) (hr : NoAcct r ∨ AnyStore P) (abi : CpiAbi)
    (instrVa infosVa infoCnt seedsVa seedsCnt : Nat) :
    Inv (SyscallInv P r i0) (invokeSigned abi invoke instrVa infosVa infoCnt seedsVa seedsCnt) := by
  unfold invokeSigned
  have sync : ∀ toMemory : Bool, Inv (SyscallInv P r i0) ((modify fun s : SysState =>
      if toMemory then
        { s with vm := { s.vm with
            toMachine := s.vm.toMachine.setMem
              (pushAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem) } }
      else
        { s with ctx := { s.ctx with
            txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } }) : SysM PUnit) := by
    intro toMemory
    apply Inv.modify
    intro s hs
    obtain ⟨hp, hc⟩ := hs
    split
    · exact ⟨hp, hc⟩
    · have hno : NoAcct s.ctx.regions ∨ AnyStore P := by
        have e : s.ctx.regions = r := hc.1
        rw [e]; exact hr
      exact ⟨pullAccounts_keep hP _ _ _ hno hp, hc⟩
  have core := invokeSignedCore_J (r := r) hP htop hinv abi instrVa infosVa infoCnt seedsVa seedsCnt
  inv_auto [sync, core]

/-- Every syscall keeps `P`, the region table and the instruction, if the
callee of an invocation keeps `P`. -/
theorem table_inv (hP : CtxInv W P) (htop : Running P i0) {invoke : Invoker}
    (hinv : InvokerKeeps P invoke) (hr : NoAcct r ∨ AnyStore P) :
    ∀ p ∈ table invoke, ∀ a b c d e, Inv (SyscallInv P r i0) (p.2 a b c d e) := by
  intro p hp a b c d e
  unfold table at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with hp | hp
  all_goals try subst hp
  all_goals first
    | exact invokeSigned_inv hP htop hinv hr _ _ _ _ _ _
    | exact Inv.and (by inv_leaf) (by inv_leaf)

end Svm.Sys
