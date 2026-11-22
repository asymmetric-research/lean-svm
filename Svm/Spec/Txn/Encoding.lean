import Svm.Spec.Txn.Message
import Svm.Spec.Crypto.Blake3
import Svm.Spec.Codec

/-! # Transaction messages

The bytes a transaction's signatures sign: legacy and v0 messages, and the v1
messages of SIMD-0385, which put the configuration and all instruction headers
in the message.  One codec per layout is both the reader that admission uses
(`Wire.parse`) and the writer of the bytes that are hashed. -/

namespace Svm

/-- The configuration flags of a v1 message: bits 0 and 1 together for the
priority fee, then one bit each for the compute unit limit, the loaded
accounts data size limit and the heap size. -/
def V1Config.flags (c : V1Config) : Nat :=
  (if c.priorityFee.isSome then 3 else 0) + (if c.computeUnitLimit.isSome then 4 else 0) +
    (if c.loadedAccountsDataSizeLimit.isSome then 8 else 0) + (if c.heapSize.isSome then 16 else 0)

namespace Wire

open Bincode Codec

/-- Account indices, one byte each, after their compact count. -/
def indices : Codec (Array Nat) :=
  (sized compactU16 1).map (·.data.map UInt8.toNat) fun xs => ⟨xs.map Nat.toUInt8⟩

/-- An instruction of a legacy or v0 message: the program's index, then its
account indices and its data, each after a compact length. -/
def instr : Codec CompiledInstr := record do
  let programIdx ← field (·.programIdx) u8
  -- SIMD-0406 counts references, including repeated indices, not distinct keys.
  let accounts ← field (·.accounts) (indices.filter (·.size ≤ 255))
  let data ← field (·.data) (sized compactU16 1)
  return { programIdx, accounts, data }

/-- An address table lookup of a v0 message, which loads at least one account. -/
def lookup : Codec TableLookup := (record do
  let key ← field (·.key) key
  let writable ← field (·.writable) indices
  let readonly ← field (·.readonly) indices
  return { key, writable, readonly }).filter fun l => l.writable.size + l.readonly.size > 0

/-- A v0 message starts with `0x80` and then the signature count; a legacy
message starts with the count. -/
def oldVersion : Codec (TxnVersion × Nat) where
  enc | (v, n) => (if v = .v0 then u8.enc 128 else .empty) ++ u8.enc n
  dec r := do
    let (first, r) ← r.u8
    if first = 128 then
      let (n, r) ← r.u8
      return ((.v0, n), r)
    return ((.legacy, first), r)

/-- A legacy or v0 message. -/
def oldMessage : Codec Txn := record do
  let (version, numSignatures) ← field (fun t => (t.version, t.numSignatures)) oldVersion
  let numReadonlySigned ← field (·.numReadonlySigned) u8
  let numReadonlyUnsigned ← field (·.numReadonlyUnsigned) u8
  let staticKeys ← field (·.staticKeys) (shortVec 64 key)
  let recentBlockhash ← field (·.recentBlockhash) (bytes 32)
  -- SIMD-0160 limits top-level instructions at admission; the execution
  -- trace limit (which includes CPIs) is a separate check.
  let instrs ← field (·.instrs) (shortVec 64 instr)
  let lookups ← field (·.lookups) (if version = .v0 then shortVec 127 lookup else const #[])
  return { version, numSignatures, numReadonlySigned, numReadonlyUnsigned, staticKeys, recentBlockhash,
           instrs, lookups }

/-- A v1 instruction's header: the program's index, the account count and the data length. -/
def v1Header : Codec (Nat × Nat × Nat) := u8.prod (u8.prod u16)

/-- The accounts and data of v1 instructions with these headers, one after another. -/
def v1Bodies (headers : Array (Nat × Nat × Nat)) : Codec (Array CompiledInstr) where
  enc ixs := ixs.foldl (fun b ix => b ++ (⟨ix.accounts.map Nat.toUInt8⟩ ++ ix.data)) .empty
  dec := (headers.mapM fun (p, a, d) => do
    let accts ← fun r => r.take a
    return { programIdx := p, accounts := accts.data.map UInt8.toNat, data := ← fun r => r.take d } :
      StateT Rd Option (Array CompiledInstr))

/-- A v1 message: the version byte `0x81`, the header, the configuration
flags, the blockhash and the counts, the addresses and the configuration
values, then every instruction's header before any instruction's accounts and
data. -/
def v1Message : Codec Txn := record do
  field (fun _ => ()) (tag u8 129)
  let numSignatures ← field (·.numSignatures) u8
  let numReadonlySigned ← field (·.numReadonlySigned) u8
  let numReadonlyUnsigned ← field (·.numReadonlyUnsigned) u8
  let flags ← field (·.v1.flags) (u32.filter fun m => m < 32 && (m % 4 == 0 || m % 4 == 3))
  let recentBlockhash ← field (·.recentBlockhash) (bytes 32)
  let ni ← field (·.instrs.size) (u8.filter (· ≤ 64))
  let nk ← field (·.staticKeys.size) (u8.filter (· ≤ 64))
  let staticKeys ← field (·.staticKeys) (many nk key)
  let priorityFee ← field (·.v1.priorityFee) (when (flags &&& 1 != 0) u64)
  let computeUnitLimit ← field (·.v1.computeUnitLimit) (when (flags &&& 4 != 0) u32)
  let loadedAccountsDataSizeLimit ← field (·.v1.loadedAccountsDataSizeLimit) (when (flags &&& 8 != 0) u32)
  let heapSize ← field (·.v1.heapSize) ((when (flags &&& 16 != 0) u32).filter fun
    | some h => 32768 ≤ h && h ≤ 262144 && h % 1024 == 0
    | none => true)
  let headers ← field (fun t => t.instrs.map fun ix => (ix.programIdx, ix.accounts.size, ix.data.size))
    (many ni v1Header)
  let instrs ← field (·.instrs) (v1Bodies headers)
  return { version := .v1, numSignatures, numReadonlySigned, numReadonlyUnsigned, staticKeys, recentBlockhash,
           instrs, v1 := { priorityFee, computeUnitLimit, loadedAccountsDataSizeLimit, heapSize } }

/-- The bytes a transaction's signatures sign. -/
def message (tx : Txn) : ByteArray := if tx.version = .v1 then v1Message.enc tx else oldMessage.enc tx

end Wire

def Txn.messageBytes := Wire.message

def messageHash (bytes : ByteArray) : ByteArray :=
  Crypto.Blake3.hash ("solana-tx-message-v1".toUTF8 ++ bytes)

def Txn.messageHash (tx : Txn) := Svm.messageHash tx.messageBytes

end Svm
