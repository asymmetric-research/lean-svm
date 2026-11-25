import Svm.Spec.Crypto.Merlin
import Svm.Spec.Crypto.Multiscalar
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

/-- `Σ kᵢ Pᵢ` for the verifier's reduced (at most 253-bit) scalars.
Keep the original radix and addition order to specify the same extended
coordinate representative, not just the same Ristretto class. -/
def msm (terms : Array (Nat × Point)) : Point := Multiscalar.sum253 Point.identity Point.add terms

/-- Ristretto equality with the identity (not Edwards projective equality). -/
def vanishes (terms : Array (Nat × Point)) : Bool :=
  Ristretto.isIdentity (msm terms)

def equation (terms : List (Int × ByteArray)) : Option Bool := do
  let decoded ← terms.mapM fun (s,b) => do return (reduced s, ← point b)
  return vanishes decoded.toArray

end Svm.Crypto.Zk
