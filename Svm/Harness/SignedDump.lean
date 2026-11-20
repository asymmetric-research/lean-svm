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

/-- Frame, authenticate and compare each packet before reading the next, so
an error names the first bad transaction. Each signature is checked once; by
`VerifiedPackets.verifyPackets_eq` the result is what `Wire.verifyPackets`
returns for the framed packets. -/
private def admitFrom : List Pb.Msg → Bincode.Rd → Nat → Except String (Admitted × Bincode.Rd)
  | [], r, _ => pure (⟨[], .nil⟩, r)
  | m :: ms, r, i => do
    let some (n, r) := r.u16 | throw s!"missing wire transaction {i}"
    let some (raw, r) := r.take n | throw s!"truncated wire transaction {i}"
    let v ← (Wire.verify raw).mapError fun e => s!"invalid block: txn {i}: {e}"
    if v.signatures != m.bytesAll 4 || v.txn != (← TxnTest.parseTxn m) then
      throw s!"invalid block: txn {i}: wire and block context disagree"
    let (a, r) ← admitFrom ms r (i + 1)
    return (⟨raw :: a.packets, .cons v a.verified⟩, r)

def checkPackets (wire : ByteArray) (msgs : Array Pb.Msg) : Except String Admitted := do
  if wire.extract 0 magic.size != magic then throw "invalid wire dump header"
  let (a, r) ← admitFrom msgs.toList ⟨wire, magic.size⟩ 0
  if r.pos != wire.size then throw "wire dump has extra transactions or trailing bytes"
  return a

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
