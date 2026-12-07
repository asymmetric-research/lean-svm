import Svm.Proof.ProgramSyscalls

/-! Lift account-table preservation from the VM's memory, logging and
return-data syscalls to the host state of a complete program invocation. -/
namespace Svm
namespace Sys
namespace AccountTable

def Same (table : Array Account) (s : SysState) := s.ctx.txn.accounts = table

variable {table : Array Account}
derive_inv_for (Same table) table charge
derive_inv_for (Same table) table chargeMemOp
derive_inv_for (Same table) table setR0
derive_inv_for (Same table) table getCtx

@[inv] theorem modifyCtx_table (f : InvokeCtx → InvokeCtx) (keep : ∀ c, (f c).txn.accounts = c.txn.accounts) :
    Inv (Same table) (modifyCtx f) := by
  constructor
  intro s h
  exact (keep s.ctx).trans h

derive_inv_for (Same table) table getMem
derive_inv_for (Same table) table setMem
derive_inv_for (Same table) table checkAlign
derive_inv_for (Same table) table finishTranslate
derive_inv_for (Same table) table ld
derive_inv_for (Same table) table touchSt
derive_inv_for (Same table) table st
derive_inv_for (Same table) table sliceLd
derive_inv_for (Same table) table sliceSt
derive_inv_for (Same table) table translateMut
derive_inv_for (Same table) table readBytes
derive_inv_for (Same table) table readSlice
derive_inv_for (Same table) table writeBytes
derive_inv_for (Same table) table writeSlice
derive_inv_for (Same table) table translateString
derive_inv_for (Same table) table panic
derive_inv_for (Same table) table log
derive_inv_for (Same table) table memmoveCore
derive_inv_for (Same table) table memcpy
derive_inv_for (Same table) table memcmp
derive_inv_for (Same table) table memset
derive_inv_for (Same table) table sysvarOut
derive_inv_for (Same table) table getSysvar
derive_inv_for (Same table) table setReturnData

end AccountTable
end Sys
/-- Syscalls whose successful returns have been proved to preserve the host
account table. VM memory and transaction return data may still change. -/
def keepsAccountTableKey (key : U32) : Bool :=
  [0x207559bd, 0x686093bb, 0xa226d3eb, memsetKey, getSysvarKey, 0x717cc4a3, 0x5fdcde31].contains key

private theorem memNames (f : FeatureSet) :
    syscallByKey f false 0x717cc4a3 = some "sol_memcpy_" ∧
    syscallByKey f false 0x5fdcde31 = some "sol_memcmp_" := by
  unfold syscallByKey registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;> cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

open Sys.AccountTable in
theorem syscallHandler_accounts {f : FeatureSet} {mem : MemCfg} {invoke : Invoker}
    {k : U32} {s s' : VmState} {c c' : InvokeCtx} (key : keepsAccountTableKey k = true)
    (ok : syscallHandler f mem invoke k s c = .exit s' c') : c'.txn.accounts = c.txn.accounts := by
  have via {sc : Syscall}
      (proof : ∀ x y z d e, Inv (Sys.AccountTable.Same c.txn.accounts) (sc x y z d e))
      (ctx : c' = (Sys.invoke sc {vm := s, ctx := c, memCfg := mem}).2.ctx) : c'.txn.accounts = c.txn.accounts := by
    rw [ctx]
    exact (proof _ _ _ _ _).keep _ rfl
  have keys : k = 0x207559bd ∨ k = 0x686093bb ∨ k = 0xa226d3eb ∨ k = memsetKey ∨ k = getSysvarKey ∨
      k = 0x717cc4a3 ∨ k = 0x5fdcde31 := by simpa [keepsAccountTableKey] using key
  rcases keys with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact via log_table (syscallHandler_ok (key := 0x207559bd) (name := "sol_log_") name_log (sc := Sys.log) rfl ok).2.2
  · exact via panic_table (syscallHandler_ok (key := 0x686093bb) (name := "sol_panic_") name_panic (sc := Sys.panic) rfl ok).2.2
  · exact via setReturnData_table (syscallHandler_ok' (key := 0xa226d3eb) (name := "sol_set_return_data") (syscallByKey_setReturnData f) (sc := Sys.setReturnData) rfl ok).2.2
  · exact via memset_table (syscallHandler_ok' (syscallByKey_memset f) (sc := Sys.memset) rfl ok).2.2
  · exact via getSysvar_table (syscallHandler_getSysvar ok).2.2
  · exact via memcpy_table (syscallHandler_ok' (key := 0x717cc4a3) (name := "sol_memcpy_") (memNames f).1 (sc := Sys.memcpy) rfl ok).2.2
  · exact via memcmp_table (syscallHandler_ok' (key := 0x5fdcde31) (name := "sol_memcmp_") (memNames f).2 (sc := Sys.memcmp) rfl ok).2.2

theorem Program.run_exit_accounts {p : Program} {f : FeatureSet} {mem : MemCfg} {invoke : Invoker}
    (calls : p.callsOnly keepsAccountTableKey = true) {s last : VmState} {c c' : InvokeCtx}
    (ok : run p (syscallHandler f mem invoke) s c = .exit last c') : c'.txn.accounts = c.txn.accounts :=
  p.run_exit_observe calls (fun ctx : InvokeCtx => ctx.txn.accounts)
    (fun _ _ _ _ _ key ok => syscallHandler_accounts key ok) ok

end Svm
