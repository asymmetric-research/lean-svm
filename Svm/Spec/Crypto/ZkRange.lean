import Svm.Spec.Crypto.ZkCommon

/-! Batched range proofs with 64, 128 or 256 total bits. The polynomial and
inner-product equations are combined with the transcript challenge `d`,
as in Firedancer `ballet/zksdk/rangeproofs/fd_rangeproofs.c`. -/
namespace Svm.Crypto.Zk
open Ed25519

private def generatorsG := Generators.vectorG.mapM fun v => point (Merlin.leBytes 32 v)
private def generatorsH := Generators.vectorH.mapM fun v => point (Merlin.leBytes 32 v)

private def innerWeights (y : Nat) (us : Array Nat) : Array Nat := Id.run do
  -- The pinned batch inversion skips zero factors and treats inverse(0) as 0.
  let product := us.foldl (fun a u => if u == 0 then a else a*u % L) (if y == 0 then 1 else y)
  let mut weights := #[powMod product (L-2) L * y % L]
  for u in us.reverse do
    weights := weights ++ weights.map (fun s => s*u*u % L)
  return weights

def rangeProof (logn : Nat) (ctx pf : ByteArray) : Option Bool := do
  guard (logn == 6 || logn == 7 || logn == 8)
  let n := 2^logn
  let lengths := (ctx.extract 256 264).data.map UInt8.toNat
  let batch := ((List.range 8).find? fun i => !nonzero (chunk ctx i)).getD 8
  let bits := lengths.extract 0 batch
  guard (bits.sum == n && bits.all (fun k => 0 < k && k ≤ 64))
  guard ((List.range (8-batch)).all fun j => lengths[batch+j]! == 0 && !nonzero (chunk ctx (batch+j)))

  let tx ← scalar (chunk pf 4)
  let txb ← scalar (chunk pf 5)
  let eb ← scalar (chunk pf 6)
  let aIdx := 7+2*logn
  let a ← scalar (chunk pf aIdx)
  let b ← scalar (chunk pf (aIdx+1))
  let pt : Nat → Option Point := fun i => do
    guard (nonzero (chunk pf i))
    point (chunk pf i)
  let A ← pt 0
  let S ← pt 1
  let T1 ← pt 2
  let T2 ← pt 3
  let dim := Merlin.leBytes 8 n
  let t := messages (transcript "batched-range-proof-instruction")
    [("commitments",ctx.extract 0 256), ("bit-lengths",ctx.extract 256 264)]
  let t := messages ((t.domain "range-proof").append "n" dim) [("A",chunk pf 0), ("S",chunk pf 1)]
  let (y,t) := challenge t "y"
  let (z,t) := challenge t "z"
  let (x,t) := challenge (messages t [("T_1",chunk pf 2), ("T_2",chunk pf 3)]) "x"
  let t := messages t [("t_x",chunk pf 4), ("t_x_blinding",chunk pf 5), ("e_blinding",chunk pf 6)]
  let (w,t) := challenge t "w"
  let (_,t) := challenge t "c" -- unused legacy challenge, still changes the transcript
  let mut tr := (t.domain "inner-product").append "n" dim
  let mut us := #[]
  let mut terms : Array (Nat × Point) := #[(1,A), (x,S)]
  for j in [:logn] do
    let i := 7+2*j
    let left ← pt i
    let right ← pt (i+1)
    let (u,next) := challenge (messages tr [("L",chunk pf i), ("R",chunk pf (i+1))]) "u"
    tr := next
    us := us.push u
    let ui := powMod u (L-2) L
    terms := (terms.push (u*u % L,left)).push (ui*ui % L,right)
  let (d,_) := challenge (messages tr [("ipp_a",chunk pf aIdx), ("ipp_b",chunk pf (aIdx+1))]) "d"
  terms := (terms.push (d*x % L,T1)).push (d*x*x % L,T2)

  let gg ← generatorsG
  let hh ← generatorsH
  let weights := innerWeights y us
  let yi := powMod y (L-2) L
  let mut yInvPow := y*yi % L
  let mut yPow := 1
  let mut sumY := 0
  let mut deltaBits := 0
  let mut zPow := z*z % L
  let mut i := 0
  for j in [:batch] do
    let C ← point (chunk ctx j)
    terms := terms.push (d*zPow % L,C)
    let k := bits[j]!
    for bit in [:k] do
      let hCoeff := reduced (((zPow * 2^bit : Nat) - (b : Int)*weights[n-1-i]!) * yInvPow + z)
      let gCoeff := reduced (-(a : Int)*weights[i]! - z)
      terms := (terms.push (hCoeff, ← hh[i]?)).push (gCoeff, ← gg[i]?)
      sumY := (sumY+yPow) % L
      yPow := yPow*y % L
      yInvPow := yInvPow*yi % L
      i := i+1
    zPow := zPow*z % L
    deltaBits := (deltaBits + zPow*(2^k-1)) % L
  let delta := reduced (((z : Int)-z*z)*sumY-deltaBits)
  let gCoeff := reduced ((w : Int)*((tx : Int)-a*b) + (d : Int)*((delta : Int)-tx))
  let hCoeff := reduced (-(eb : Int)-(d : Int)*txb)
  return vanishes ((terms.push (gCoeff, ← point G)).push (hCoeff, ← point H))

end Svm.Crypto.Zk
