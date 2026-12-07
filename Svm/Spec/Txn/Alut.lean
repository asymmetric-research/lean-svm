import Svm.Spec.Codec
import Svm.Spec.Txn.Message
import Svm.Spec.Txn.Error

/-!
# Address lookup tables

A v0 transaction names further accounts by index into on-chain tables.
SIMD-0128 moved *instructions that manage tables* to Core BPF. Resolving
addresses during transaction admission remains a runtime operation.

Models: Firedancer `fd_alut_interp_next`, `fd_alut_active_addresses_len`
(`src/flamenco/runtime/fd_alut.h`),
`fd_runtime_load_txn_address_lookup_tables` (`fd_runtime.c`).
Agave: `accounts-db` (`load_lookup_table_addresses`),
`address-lookup-table-interface` (`AddressLookupTable::lookup`).

A table account is a 56-byte header (state tag, deactivation slot, last
extended slot and the number of entries before that extension, authority)
followed by 32-byte addresses.  Entries added in the current slot cannot be
used yet, and a table stays usable as long as its deactivation slot is still in
the slot hashes sysvar.
-/

namespace Svm

/-- `FD_LOOKUP_TABLE_META_SIZE`. -/
def lookupTableMetaSize : Nat := 56
/-- `FD_LOOKUP_TABLE_SZ_MAX`: header plus 256 addresses. -/
def lookupTableSizeMax : Nat := lookupTableMetaSize + 256 * 32

structure LookupTableMeta where
  deactivationSlot : Nat
  lastExtendedSlot : Nat
  lastExtendedSlotStartIndex : Nat

open Bincode Codec in
/-- bincode `ProgramState::LookupTable(LookupTableMeta)`: the header of an
initialised table.  The authority is read but not kept. -/
def LookupTableMeta.codec : Codec LookupTableMeta := record do
  field (fun _ => ()) (tag u32 1)
  let deactivationSlot ← field (·.deactivationSlot) u64
  let lastExtendedSlot ← field (·.lastExtendedSlot) u64
  let lastExtendedSlotStartIndex ← field (·.lastExtendedSlotStartIndex) u8
  let _ ← field (fun _ => none) (option key)  -- the authority
  field (fun _ => ()) (skip 2)  -- padding
  return { deactivationSlot, lastExtendedSlot, lastExtendedSlotStartIndex }

/-- Firedancer `fd_alut_state_decode` on the header. -/
def LookupTableMeta.decode (d : ByteArray) : Option LookupTableMeta := LookupTableMeta.codec.decode d

/-- Firedancer `fd_alut_slot_hashes_position`: Rust's `binary_search_by`
over the slot hashes (newest slot first), reproduced step for step so that
unsorted inputs give the same answer.  `slots` are the entries' slots. -/
def slotHashesContains (slots : Array Nat) (slot : Nat) : Bool :=
  let rec go (fuel base size : Nat) : Nat :=
    match fuel with
    | 0 => base
    | fuel + 1 =>
      if size ≤ 1 then base
      else
        let half := size / 2
        let mid := base + half
        go fuel (if slot > slots.getD mid 0 then base else mid) (size - half)
  slots.size ≠ 0 && slots.getD (go slots.size 0 slots.size) 0 = slot

/-- Firedancer `fd_alut_interp_next`: the addresses one lookup loads, as
(writable, readonly). -/
def resolveLookup (slot : Nat) (slotHashes : Array Nat) (lk : TableLookup) (owner : Pubkey)
    (data : ByteArray) : Except TxnError (Array Pubkey × Array Pubkey) := do
  if owner ≠ Pubkey.addressLookupTableProgram then throw .invalidAddressLookupTableOwner
  if data.size < lookupTableMetaSize then throw .invalidAddressLookupTableData
  let some m := LookupTableMeta.decode (data.extract 0 lookupTableMetaSize)
    | throw .invalidAddressLookupTableData
  if (data.size - lookupTableMetaSize) % 32 ≠ 0 then throw .invalidAddressLookupTableData
  let count := (data.size - lookupTableMetaSize) / 32
  let active := m.deactivationSlot = 2 ^ 64 - 1 || m.deactivationSlot = slot
    || slotHashesContains slotHashes m.deactivationSlot
  if !active then throw .addressLookupTableNotFound
  let usable := if slot > m.lastExtendedSlot then count else m.lastExtendedSlotStartIndex
  if usable > count then throw .invalidAddressLookupTableData
  let pick (idxs : Array Nat) : Except TxnError (Array Pubkey) :=
    idxs.mapM fun i => do
      if i ≥ usable then throw .invalidAddressLookupTableIndex
      match Pubkey.ofBytes? (data.extract (lookupTableMetaSize + 32 * i) (lookupTableMetaSize + 32 * i + 32)) with
      | some k => pure k
      | none => throw .invalidAddressLookupTableData
  return (← pick lk.writable, ← pick lk.readonly)

/-- Firedancer `fd_runtime_load_txn_address_lookup_tables`: the accounts a
transaction loads from tables, writable ones first.  `account` reads the
account store. -/
def Txn.lookupKeys (tx : Txn) (slot : Nat) (slotHashes : Array Nat)
    (account : Pubkey → Option Account) : Except TxnError (Array Pubkey) := do
  let .v0 lookups := tx.format | return #[]
  let mut writable : Array Pubkey := #[]
  let mut readonly : Array Pubkey := #[]
  for lk in lookups do
    let some a := account lk.key | throw .addressLookupTableNotFound
    if a.owner ≠ Pubkey.addressLookupTableProgram then throw .invalidAddressLookupTableOwner
    if a.data.size > lookupTableSizeMax then throw .invalidAddressLookupTableData
    if a.lamports = 0 then throw .addressLookupTableNotFound
    let (w, r) ← resolveLookup slot slotHashes lk a.owner a.data
    writable := writable ++ w
    readonly := readonly ++ r
  return writable ++ readonly

end Svm
