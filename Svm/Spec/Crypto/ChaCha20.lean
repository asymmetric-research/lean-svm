/-!
# ChaCha20 as a random number generator

The ChaCha20 block function (Bernstein's original layout: 64-bit block
counter, 64-bit nonce) and the generator Solana derives from it,
`rand_chacha::ChaCha20Rng`: the key stream of a 32-byte seed with a zero
nonce, read as consecutive little-endian 64-bit words.
Firedancer: `src/ballet/chacha/fd_chacha.c`, `fd_chacha_rng.h`.
-/

namespace Svm.Crypto.ChaCha20

@[inline] def rotl (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- One quarter round on words `a`, `b`, `c`, `d` of the state. The indices
are checked against the state size where the round is applied. -/
@[inline] def quarterRound (s : Vector UInt32 16) (a b c d : Nat)
    (ha : a < 16 := by decide) (hb : b < 16 := by decide)
    (hc : c < 16 := by decide) (hd : d < 16 := by decide) : Vector UInt32 16 :=
  let sa := s[a] + s[b]
  let sd := rotl (s[d] ^^^ sa) 16
  let sc := s[c] + sd
  let sb := rotl (s[b] ^^^ sc) 12
  let sa := sa + sb
  let sd := rotl (sd ^^^ sa) 8
  let sc := sc + sd
  let sb := rotl (sb ^^^ sc) 7
  (((s.set a sa).set b sb).set c sc).set d sd

def doubleRound (s : Vector UInt32 16) : Vector UInt32 16 :=
  let s := quarterRound s 0 4 8 12
  let s := quarterRound s 1 5 9 13
  let s := quarterRound s 2 6 10 14
  let s := quarterRound s 3 7 11 15
  let s := quarterRound s 0 5 10 15
  let s := quarterRound s 1 6 11 12
  let s := quarterRound s 2 7 8 13
  quarterRound s 3 4 9 14

def word (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 ||| ((b.get! (i + 1)).toUInt32 <<< 8) ||| ((b.get! (i + 2)).toUInt32 <<< 16)
    ||| ((b.get! (i + 3)).toUInt32 <<< 24)

/-- The 16 output words of block number `idx` under a 32-byte key and a
zero nonce. -/
def block (key : ByteArray) (idx : Nat) : Vector UInt32 16 :=
  let init : Vector UInt32 16 :=
    (#v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] : Vector UInt32 4)
      ++ (Vector.range 8).map (fun i => word key (4 * i))
      ++ #v[UInt32.ofNat (idx % 2 ^ 32), UInt32.ofNat (idx / 2 ^ 32 % 2 ^ 32), 0, 0]
  let s := (List.range 10).foldl (fun s _ => doubleRound s) init
  s.zipWith (· + ·) init

/-- The generator: a seed and how many 64-bit words were drawn. -/
structure Rng where
  key : ByteArray
  pos : Nat := 0

/-- The next 64-bit word of the stream. -/
def Rng.next (r : Rng) : Nat × Rng :=
  let blk := r.pos / 8
  let words := block r.key blk
  let j := 2 * (r.pos % 8)
  (words[j].toNat + 2 ^ 32 * words[j + 1].toNat,
   { r with pos := r.pos + 1 })

/-- A uniform value in `[0, n)` by rejection, as `rand` 0.7 samples a
`u64` range (Firedancer `fd_chacha_rng_ulong_roll`, `MODE_MOD`): the high
half of `v * n` for the first word `v` whose low half falls in the zone.
`fuel` bounds the number of words drawn; each is accepted with probability
above one half. -/
def Rng.roll (r : Rng) (n : Nat) : Nat → Option (Nat × Rng)
  | 0 => none
  | fuel + 1 =>
    let zone := 2 ^ 64 - 1 - (2 ^ 64 - n) % n
    let (v, r) := r.next
    if v * n % 2 ^ 64 ≤ zone then some (v * n / 2 ^ 64, r) else r.roll n fuel

end Svm.Crypto.ChaCha20
