import Svm.Spec.Runtime.Borrowed
import Svm.Spec.Runtime.Serialize

/-!
# Accounts and the memory regions that map them

While a program runs, two things about an account live in the VM's memory
rather than in the transaction's account table:

* with `account_data_direct_mapping`, the account's data: the data region
  *is* the account's data (Firedancer points the region at the account);
* with SIMD-0460 (`virtual_address_space_adjustments`), the account's length after a
  store past the end of its region grew both
  (`fd_vm_handle_input_mem_region_oob`), and the transaction's running
  total of such growth.

The VM knows nothing about accounts, so the model keeps this state in
`Memory` during execution and transfers it at the points where accounts are
read or written from outside the VM: when the program stops, and around a
cross-program invocation.  `pullAccounts` brings the account table up to
date with memory; `pushAccounts` does the reverse after accounts changed
behind the VM's back.
-/

namespace Svm

/-- Bring the account table up to date with the VM's memory: directly
mapped data is the account's data, an account region that grew grows the
account with zeros, and the growth total is the memory's. -/
def pullAccounts (regions : Array RegionDesc) (instr : InstrInfo) (t : TxnCtx) (mem : Memory) :
    TxnCtx :=
  (regions.zip mem.input).foldl (init := { t with resizeDelta := mem.resizeDelta })
    fun t (desc, r) =>
      match desc.account with
      | none => t
      | some i => t.syncMappedData instr i desc.direct r

/-- Bring the VM's memory up to date with the account table, so that
`pullAccounts` changes nothing: directly mapped regions show the accounts'
data, no other account region is longer than its account, and the growth
total is the transaction's. -/
def pushAccounts (regions : Array RegionDesc) (instr : InstrInfo) (t : TxnCtx) (mem : Memory) :
    Memory :=
  { mem with
    resizeDelta := t.resizeDelta
    input := mem.input.mapIdx fun i r =>
      match regions[i]? with
      | some d =>
        match d.account with
        | some pos =>
          let data := match t.instrAcct? instr pos with
            | none => r.data
            | some (_, a) => if d.direct then a.data
                else if r.data.size > a.data.size then r.data.extract 0 a.data.size else r.data
          -- CPI may revoke ownership. Never grant a permission here;
          -- `updateCallerRegion` handles legitimate changes to writability.
          { r with data, writable := r.writable && (t.canDataBeChanged instr pos).isOk }
        | none => r
      | none => r }

end Svm
