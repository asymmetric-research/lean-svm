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

/-- Split off the packets of `n` transactions. Stops at the first missing or
truncated packet and names it. -/
private def frame : Nat → Bincode.Rd → Nat → List ByteArray × Option String × Bincode.Rd
  | 0, r, _ => ([], none, r)
  | n + 1, r, i =>
    match r.u16 with
    | none => ([], some s!"missing wire transaction {i}", r)
    | some (len, r) =>
      match r.take len with
      | none => ([], some s!"truncated wire transaction {i}", r)
      | some (raw, r) =>
        let (rest, err, r) := frame n r (i + 1)
        (raw :: rest, err, r)

/-- A framed packet and its authentication, running on the thread pool. -/
private abbrev Pending := (raw : ByteArray) × Task (Except Wire.Error (Wire.VerifiedTxn raw))

/-- Compare each authenticated packet with its block-context transaction, in
block order, so an error names the first bad transaction. Each signature is
checked once; by `VerifiedPackets.verifyPackets_eq` the result is what
`Wire.verifyPackets` returns for the framed packets. -/
private def admitFrom : List Pb.Msg → List Pending → Option String → Nat → Except String Admitted
  | [], _, _, _ => pure ⟨[], .nil⟩
  | _ :: _, [], err, i => throw (err.getD s!"missing wire transaction {i}")
  | m :: ms, ⟨raw, t⟩ :: ps, err, i => do
    let v ← t.get.mapError fun e => s!"invalid block: txn {i}: {e}"
    if v.signatures != m.bytesAll 4 || v.txn != (← TxnTest.parseTxn m) then
      throw s!"invalid block: txn {i}: wire and block context disagree"
    let a ← admitFrom ms ps err (i + 1)
    return ⟨raw :: a.packets, .cons v a.verified⟩

def checkPackets (wire : ByteArray) (msgs : Array Pb.Msg) : Except String Admitted := do
  if wire.extract 0 magic.size != magic then throw "invalid wire dump header"
  let (raws, err, r) := frame msgs.size ⟨wire, magic.size⟩ 0
  -- Every framed packet is authenticated in parallel before the first is compared.
  let pending : List Pending := raws.map fun raw => ⟨raw, Task.spawn fun _ => Wire.verify raw⟩
  let a ← admitFrom msgs.toList pending err 0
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
      Bincode.Codec.compactU16.enc sigs.size ++ ss ++ tx.messageBytes
    bytes := bytes ++ Bytes.le 2 raw.size ++ raw
  let _ ← checkPackets bytes msgs
  return bytes

end Svm.Harness.SignedDump
