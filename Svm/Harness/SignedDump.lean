import Svm.Harness.TxnTest
import Svm.Spec.Txn.Wire

/-! A `.wire` sidecar is `SVMWIRE1` followed by a little-endian u16 length
and the original payload for each transaction, in block order. Check both
representations: a stale sidecar or a changed signature in *either* file
is an error. Only the wire decoder's transaction goes to execution. -/

namespace Svm.Harness.SignedDump

def magic := "SVMWIRE1".toUTF8

def admit (wire : ByteArray) (msgs : Array Pb.Msg) : Except String (Array Txn) := do
  if wire.extract 0 magic.size != magic then throw "invalid wire dump header"
  let mut r : Bincode.Rd := ⟨wire, magic.size⟩
  let mut txs := #[]
  for m in msgs do
    let some (n, r') := r.u16 | throw s!"missing wire transaction {txs.size}"
    let some (raw, next) := r'.take n | throw s!"truncated wire transaction {txs.size}"
    let v ← (Wire.verify raw).mapError fun e => s!"invalid block: txn {txs.size}: {e}"
    if v.signatures != m.bytesAll 4 || v.txn != (← TxnTest.parseTxn m) then
      throw s!"invalid block: txn {txs.size}: wire and block context disagree"
    txs := txs.push v.txn
    r := next
  if r.pos != wire.size then throw "wire dump has extra transactions or trailing bytes"
  return txs

/-- Explicit migration for historical dumps with full signatures. This
recovers a candidate packet, not evidence of the ledger's original framing.
Validate every packet before writing any sidecar. -/
def recover (ctx : ByteArray) : Except String ByteArray := do
  let some input := Pb.decode ctx | throw "bad block context"
  let some msgs := input.subs 1 | throw "bad transactions"
  let mut bytes := magic
  for m in msgs do
    let tx ← TxnTest.parseTxn m
    let sigs := m.bytesAll 4
    let ss := sigs.foldl (· ++ ·) ByteArray.empty
    let raw := if tx.version = .v1 then tx.messageBytes ++ ss else
      Wire.short sigs.size ++ ss ++ tx.messageBytes
    bytes := bytes ++ Wire.le 2 raw.size ++ raw
  let _ ← admit bytes msgs
  return bytes

end Svm.Harness.SignedDump
