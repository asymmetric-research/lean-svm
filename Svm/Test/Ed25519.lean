import Svm.Exec.Ed25519

/-! Exercise the compiled carry chain at its loose-limb bound, and the
scalar loop on coordinates that must not be reduced before the first add. -/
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
  let raw : Point := ⟨3*p+7,2,p+11,2*p+13⟩
  for (n,k) in #[(0,1),(1,1),(7,93),(257,2^256+1)] do
    let a := Exec.Ed25519.mul k raw n
    let b := Point.mul.go n k raw Point.identity
    unless (a.x,a.y,a.z,a.t) == (b.x,b.y,b.z,b.t) do
      throw (IO.userError s!"scalar multiplication changed coordinates at {n} bits")
  IO.println "Ed25519: loose carries and unreduced input coordinates matched"

end Svm.Test.Ed25519
