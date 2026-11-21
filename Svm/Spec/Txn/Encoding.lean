import Svm.Spec.Txn.Message
import Svm.Spec.Crypto.Blake3

/-! The bytes signed by a transaction, excluding the signatures themselves.
SIMD-0385 puts the v1 configuration and all instruction headers in this message.
The checked wire decoder establishes `tx.messageBytes = signedSlice` before
any such `tx` is passed to execution or the status cache. -/

namespace Svm
namespace Wire

def le (width n : Nat) : ByteArray :=
  ⟨(Array.range width).map fun i => (n >>> (8 * i)).toUInt8⟩

def short (n : Nat) : ByteArray :=
  if n < 128 then le 1 n
  else if n < 16384 then le 1 (n ||| 128) ++ le 1 (n >>> 7)
  else le 1 (n ||| 128) ++ le 1 ((n >>> 7) ||| 128) ++ le 1 (n >>> 14)

private def concat (xs : Array α) (f : α → ByteArray) : ByteArray :=
  xs.foldl (fun acc x => acc ++ f x) .empty

private def indices (xs : Array Nat) : ByteArray := ⟨xs.map Nat.toUInt8⟩

private def sized (b : ByteArray) := short b.size ++ b

def message (tx : Txn) : ByteArray := Id.run do
  let header := le 1 tx.numSignatures ++ le 1 tx.numReadonlySigned ++ le 1 tx.numReadonlyUnsigned
  let keys := concat tx.staticKeys (·.bytes)
  if tx.version = .v1 then
    let c := tx.v1
    let opts := [(c.priorityFee, 3, 8), (c.computeUnitLimit, 4, 4),
      (c.loadedAccountsDataSizeLimit, 8, 4), (c.heapSize, 16, 4)]
    let (mask, values) := opts.foldl (init := (0, ByteArray.empty)) fun (m, b) (v, bit, n) =>
      match v with | none => (m, b) | some x => (m + bit, b ++ le n x)
    return le 1 129 ++ header ++ le 4 mask ++ tx.recentBlockhash ++ le 1 tx.instrs.size
      ++ le 1 tx.staticKeys.size ++ keys ++ values ++ concat tx.instrs (fun ix =>
        le 1 ix.programIdx ++ le 1 ix.accounts.size ++ le 2 ix.data.size)
      ++ concat tx.instrs (fun ix => indices ix.accounts ++ ix.data)
  let v0 := tx.version = .v0
  return (if v0 then le 1 128 else .empty) ++ header ++ short tx.staticKeys.size ++ keys
    ++ tx.recentBlockhash ++ short tx.instrs.size ++ concat tx.instrs (fun ix =>
      le 1 ix.programIdx ++ sized (indices ix.accounts) ++ sized ix.data)
    ++ (if v0 then short tx.lookups.size ++ concat tx.lookups (fun l =>
        l.key.bytes ++ sized (indices l.writable) ++ sized (indices l.readonly)) else .empty)

end Wire

def Txn.messageBytes := Wire.message

def messageHash (bytes : ByteArray) : ByteArray :=
  Crypto.Blake3.hash ("solana-tx-message-v1".toUTF8 ++ bytes)

def Txn.messageHash (tx : Txn) := Svm.messageHash tx.messageBytes

end Svm
