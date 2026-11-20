import Svm.Spec.WireBlock

open Svm

private def hex (bs : ByteArray) : String := String.ofList <|
  bs.data.toList.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]

def main (args : List String) : IO Unit := do
  for file in args do
    let raw ← IO.FS.readBinFile file
    match Wire.parse raw with
    | none =>
      if let .error .malformedPacket := Wire.verify raw then IO.println "malformed"
      else throw (IO.userError "parse and verify disagree")
    | some s =>
      let status := match Wire.verify raw with
        | .ok _ => "verified"
        | .error .invalidSignature => "signature"
        | .error e => toString e
      let keys := (s.txn.staticKeys.extract 0 s.txn.numSignatures).foldl (fun b k => b ++ k.bytes) ByteArray.empty
      IO.println s!"{status} {hex s.message} {hex keys}"
