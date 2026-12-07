import Svm.Spec.Crypto.PoseidonParams
import Svm.Spec.Crypto.Bn254

/-!
# Poseidon hash

The Poseidon sponge permutation over the BN254 scalar field with the circom
parameters: S-box `x⁵`, 8 full rounds, and 56 to 66 partial rounds
depending on the width.  Firedancer: `src/ballet/bn254/fd_poseidon.c`
(which runs an optimized but equivalent schedule).  Agave: `solana-poseidon`
(`light-poseidon`).

The hash of `n ≤ 12` field elements is the first element of the permuted
state `(0, x₁, …, xₙ)`.
-/

namespace Svm.Crypto.Poseidon

/-- The field: the BN254 group order. -/
abbrev q : Nat := Bn254.r

/-- Partial rounds for widths 2 to 13. -/
def partialRounds : Nat → Nat
  | 2 => 56 | 3 => 57 | 4 => 56 | 5 => 60 | 6 => 60 | 7 => 63 | 8 => 64 | 9 => 63
  | 10 => 60 | 11 => 66 | 12 => 60 | 13 => 65 | _ => 0

def fullRounds : Nat := 8

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- The field elements of a table. -/
def parse (s : String) : Array (Fp q) :=
  (s.foldl (init := ((#[] : Array (Fp q)), 0, 0)) fun (acc, cur, n) c =>
    let cur := cur * 16 + hexDigit c
    if n = 63 then (acc.push (Fp.reduce q cur), 0, 0) else (acc, cur, n + 1)).1

def pow5 (x : Fp q) : Fp q :=
  let x2 := x * x
  x2 * x2 * x

/-- The permutation on a state of `w` elements. -/
def permute (w : Nat) (state : Array (Fp q)) : Array (Fp q) :=
  let ark := parse (arkHex w)
  let mds := parse (mdsHex w)
  let rp := partialRounds w
  (List.range (fullRounds + rp)).foldl (init := state) fun st round =>
    let st := st.mapIdx fun i x => x + ark[round * w + i]!
    let full := round < fullRounds / 2 || round ≥ fullRounds / 2 + rp
    let st := st.mapIdx fun i x => if full || i = 0 then pow5 x else x
    (Array.range w).map fun i =>
      (List.range w).foldl (fun acc j => acc + st[j]! * mds[i * w + j]!) 0

/-- The hash of 1 to 12 field elements. -/
def hash (inputs : Array (Fp q)) : Option (Fp q) :=
  if inputs.size = 0 || inputs.size > 12 then none
  else (permute (inputs.size + 1) (#[0] ++ inputs))[0]?

end Svm.Crypto.Poseidon
