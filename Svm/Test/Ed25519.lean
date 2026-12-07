import Svm.Exec.Ed25519
import Svm.Spec.Crypto.Ristretto

/-! Exercise the compiled carry chain at its loose-limb bound, and the
scalar loop from bit zero on canonical coordinates. -/
open Svm Crypto.Ed25519 Exec.Field25519

namespace Svm.Test.Ed25519

private def loose : Limbs.Fe :=
  let m : Limbs.Word (2^23-1) := ⟨8388607, by decide⟩
  ⟨m,m,m,m,m,m,m,m,m,m,m,m⟩

def run : IO Unit := do
  let xs := #[loose, Limbs.encode 0, Limbs.encode (p-1), Limbs.encode (p+1),
              Limbs.encode (2^512-1)]
  for a in xs do
    for b in xs do
      let (x,y) := (Limbs.repr a, Limbs.repr b)
      unless Limbs.repr (Limbs.mul a b) == x*y%p &&
             Limbs.repr (Limbs.add a b) == (x+y)%p &&
             Limbs.repr (Limbs.sub a b) == (x+p-y)%p do
        throw (IO.userError "noncanonical limb arithmetic")
  let reduce := Crypto.Fp.reduce p
  let pt : Point := ⟨reduce (3*p+7), 2, reduce (p+11), reduce (2*p+13)⟩
  unless (pt.x, pt.y, pt.z, pt.t) == (7, 2, 11, 13) && (pt.y - pt.x).val == p-5 do
    throw (IO.userError "Edwards coordinate reduction or subtraction")
  let some identity := decompress (Bytes.le 32 (p+1))
    | throw (IO.userError "Edwards rejected a reducible y encoding")
  unless identity.eq Point.identity && (Ristretto.decode (Bytes.le 32 (2*p))).isNone do
    throw (IO.userError "Edwards and Ristretto wire canonicality")
  for (n,k) in #[(0,1),(1,1),(7,93),(257,2^256+1)] do
    let a := Exec.Ed25519.mul k pt n
    let b := Point.mul.go n k pt Point.identity
    unless (a.x,a.y,a.z,a.t) == (b.x,b.y,b.z,b.t) do
      throw (IO.userError s!"scalar multiplication changed coordinates at {n} bits")
  IO.println "Ed25519: loose carries, canonical coordinates and decoding matched"

end Svm.Test.Ed25519
