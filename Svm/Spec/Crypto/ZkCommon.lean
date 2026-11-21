import Svm.Spec.Crypto.Merlin
import Svm.Spec.Crypto.Ristretto
import Svm.Spec.Crypto.ZkGenerators

/-! Shared transcript, scalar and Ristretto operations for the ZK ElGamal
proof verifiers. Wire scalars must be canonical; challenges are reduced. -/
namespace Svm.Crypto.Zk
open Ed25519

def chunk (b : ByteArray) (i : Nat) := b.extract (32*i) (32*(i+1))
def nonzero (b : ByteArray) := b.data.any (· != 0)
def scalar (b : ByteArray) : Option Nat := do
  guard (b.size == 32 && scalarCanonical b)
  return loadLE b 0 32

def point (b : ByteArray) : Option Point := do
  guard (b.size == 32)
  Ristretto.decode b

def G := Merlin.leBytes 32 Generators.baseG
def H := Merlin.leBytes 32 Generators.baseH

def transcript (label : String) : Merlin :=
  (Merlin.init "solana-zk-elgamal-proof-program-v1").domain label

def messages (t : Merlin) (fields : List (String × ByteArray)) : Merlin :=
  fields.foldl (fun s (k,v) => s.append k v) t

def challenge (t : Merlin) (label : String) : Nat × Merlin :=
  let (b,t) := t.challenge label 64
  (loadLE b 0 64 % L, t)

def reduced (s : Int) : Nat := (s % (L : Int)).toNat

/-- Windowed multiscalar multiplication in the prime-order quotient. In each
window bucket j contributes j times, via descending partial sums. -/
def msm (terms : Array (Nat × Point)) : Point := Id.run do
  let width := if terms.size < 32 then 3 else 6
  let radix := 2^width
  let windows := (253 + width - 1) / width
  let mut acc := Point.identity
  for window in [:windows] do
    for _ in [:width] do acc := acc.add acc
    let off := (windows-1-window)*width
    let mut buckets := Array.replicate radix Point.identity
    for (k,p) in terms do
      let digit := (k >>> off) % radix
      if digit != 0 then buckets := buckets.modify digit (·.add p)
    let mut sum := Point.identity
    for i in [1:radix] do
      sum := sum.add (buckets.getD (radix-i) Point.identity)
      acc := acc.add sum
  return acc

/-- Ristretto equality with the identity (not Edwards projective equality). -/
def vanishes (terms : Array (Nat × Point)) : Bool :=
  let p := msm terms
  p.x == 0 || p.y == 0

def equation (terms : List (Int × ByteArray)) : Option Bool := do
  let decoded ← terms.mapM fun (s,b) => do return (reduced s, ← point b)
  return vanishes decoded.toArray

end Svm.Crypto.Zk
