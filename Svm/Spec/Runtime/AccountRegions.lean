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
      match desc.account.bind (t.instrAcct? instr) with
      | none => t
      | some (idx, a) =>
        if desc.direct then t.setAccount idx { a with data := r.data }
        else if r.data.size > a.data.size then
          t.setAccount idx
            { a with data := a.data ++ ByteArray.mk (Array.replicate (r.data.size - a.data.size) 0) }
        else t

/-- Bring the VM's memory up to date with the account table, so that
`pullAccounts` changes nothing: directly mapped regions show the accounts'
data, no other account region is longer than its account, and the growth
total is the transaction's. -/
def pushAccounts (regions : Array RegionDesc) (instr : InstrInfo) (t : TxnCtx) (mem : Memory) :
    Memory :=
  { mem with
    resizeDelta := t.resizeDelta
    input := mem.input.mapIdx fun i r =>
      match (regions[i]?.bind (·.account)).bind (t.instrAcct? instr) with
      | none => r
      | some (_, a) =>
        if (regions[i]?.map (·.direct)).getD false then { r with data := a.data }
        else if r.data.size > a.data.size then { r with data := r.data.extract 0 a.data.size }
        else r }

end Svm
