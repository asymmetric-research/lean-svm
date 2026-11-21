import Svm.Spec.Crypto.SipHash

namespace Svm.Test.SipHash

/-- Firedancer `test_siphash13.c`: a nonzero key and messages of successive
bytes. Check the empty message, both sides of a word boundary, and a long tail. -/
def run : IO Unit := do
  let bytes : ByteArray := ⟨(Array.range 64).map UInt8.ofNat⟩
  let vectors : List (Nat × UInt64) := [
    (0, 0xabac0158050fc4dc), (7, 0xd3927d989bb11140), (8, 0x369095118d299a8e),
    (9, 0x25a48eb36c063de4), (63, 0x9d199062b7bbb3a8)]
  for (size, expected) in vectors do
    let hash := Crypto.SipHash.hash13 0x0706050403020100 0x0f0e0d0c0b0a0908 (bytes.extract 0 size)
    unless hash == expected do throw (IO.userError s!"SipHash-1-3 mismatch for {size} bytes")

end Svm.Test.SipHash
