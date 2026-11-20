import Svm.Harness.TxnTest
import Svm.Spec.WireBlock

/-! A `.wire` sidecar is `SVMWIRE1` followed by a little-endian u16 length
and the original payload for each transaction, in block order. Check both
representations: a stale sidecar or a changed signature in *either* file
is an error. Only the wire decoder's transaction goes to execution. -/

namespace Svm.Harness.SignedDump

def magic := "SVMWIRE1".toUTF8

structure Admitted where
  packets : List ByteArray
  verified : Wire.VerifiedPackets packets

def checkPackets (wire : ByteArray) (msgs : Array Pb.Msg) : Except String Admitted := do
  if wire.extract 0 magic.size != magic then throw "invalid wire dump header"
  let mut r : Bincode.Rd := ⟨wire, magic.size⟩
  let mut packets := #[]
  for i in [:msgs.size] do
    let some (n, r') := r.u16 | throw s!"missing wire transaction {i}"
    let some (raw, next) := r'.take n | throw s!"truncated wire transaction {i}"
    packets := packets.push raw
    r := next
  if r.pos != wire.size then throw "wire dump has extra transactions or trailing bytes"
  let rs := packets.toList
  let vs ← (Wire.verifyPackets rs).mapError fun e => s!"invalid block: txn {e.index}: {e.cause}"
  for s in vs.signed, m in msgs, i in [:msgs.size] do
    if s.signatures != m.bytesAll 4 || s.txn != (← TxnTest.parseTxn m) then
      throw s!"invalid block: txn {i}: wire and block context disagree"
  return ⟨rs, vs⟩

/-- Projection for per-transaction diagnostics and timings. -/
def admit (wire : ByteArray) (msgs : Array Pb.Msg) : Except String (Array Txn) := do
  return (← checkPackets wire msgs).verified.txns.toArray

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
  let _ ← checkPackets bytes msgs
  return bytes

end Svm.Harness.SignedDump
