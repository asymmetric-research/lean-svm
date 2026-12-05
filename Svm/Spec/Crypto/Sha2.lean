/-!
# SHA-2 (FIPS 180-4)

The compression function, padding and hashing shared by SHA-256 and SHA-512,
which differ only in their word size, round constants, initial state and
rotation amounts.  A block is sixteen words; the message length is written
in two words.
-/

namespace Svm.Crypto.Sha2

/-- A machine word of `bytes` bytes. -/
class Word (W : Type) extends Add W, XorOp W, AndOp W, OrOp W, Complement W, ShiftLeft W, ShiftRight W,
    Inhabited W where
  bytes : Nat
  ofNat : Nat → W
  toNat : W → Nat

instance : Word UInt32 where
  bytes := 4
  ofNat := UInt32.ofNat
  toNat := UInt32.toNat

instance : Word UInt64 where
  bytes := 8
  ofNat := UInt64.ofNat
  toNat := UInt64.toNat

/-- One member of the family.  `sig0`/`sig1` (FIPS `σ₀`/`σ₁`) are two
rotations and a shift; `Sig0`/`Sig1` (FIPS `Σ₀`/`Σ₁`) are three rotations. -/
structure Params (W : Type) where
  /-- One constant per round. -/
  k : Array W
  h0 : Array W
  sig0 : Nat × Nat × Nat
  sig1 : Nat × Nat × Nat
  Sig0 : Nat × Nat × Nat
  Sig1 : Nat × Nat × Nat

variable {W : Type} [Word W]

@[inline] def rotr (x : W) (n : Nat) : W :=
  (x >>> Word.ofNat n) ||| (x <<< Word.ofNat (8 * Word.bytes W - n))

@[inline] def sig (x : W) : Nat × Nat × Nat → W
  | (a, b, c) => rotr x a ^^^ rotr x b ^^^ (x >>> Word.ofNat c)

@[inline] def Sig (x : W) : Nat × Nat × Nat → W
  | (a, b, c) => rotr x a ^^^ rotr x b ^^^ rotr x c

/-- Big-endian word at byte offset `p`. -/
@[inline] def loadBE (b : ByteArray) (p : Nat) : W := Id.run do
  let mut v : W := Word.ofNat 0
  for i in [0:Word.bytes W] do
    v := (v <<< Word.ofNat 8) ||| Word.ofNat (b.get! (p + i)).toNat
  return v

/-- Compress the block at offset `off` into the state. -/
@[inline] def compress (P : Params W) (st : Array W) (b : ByteArray) (off : Nat) : Array W := Id.run do
  let rounds := P.k.size
  let mut w : Array W := Array.replicate rounds (Word.ofNat 0)
  for i in [0:16] do
    w := w.set! i (loadBE b (off + Word.bytes W * i))
  for i in [16:rounds] do
    w := w.set! i (w[i - 16]! + sig w[i - 15]! P.sig0 + w[i - 7]! + sig w[i - 2]! P.sig1)
  let mut a := st[0]!
  let mut b' := st[1]!
  let mut c := st[2]!
  let mut d := st[3]!
  let mut e := st[4]!
  let mut f := st[5]!
  let mut g := st[6]!
  let mut h := st[7]!
  for i in [0:rounds] do
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := h + Sig e P.Sig1 + ch + P.k[i]! + w[i]!
    let maj := (a &&& b') ^^^ (a &&& c) ^^^ (b' &&& c)
    let t2 := Sig a P.Sig0 + maj
    h := g; g := f; f := e; e := d + t1
    d := c; c := b'; b' := a; a := t1 + t2
  return #[st[0]! + a, st[1]! + b', st[2]! + c, st[3]! + d, st[4]! + e, st[5]! + f,
           st[6]! + g, st[7]! + h]

/-- Message padding for `bytes`-byte words: 0x80, zeros up to two words
short of a block, then the big-endian bit length in two words. -/
def pad (bytes : Nat) (msg : ByteArray) : ByteArray :=
  let block := 16 * bytes
  let lenSize := 2 * bytes
  let bits := msg.size * 8
  let zeros := (2 * block - lenSize - 1 - msg.size % block) % block
  (msg.push 0x80) ++ ByteArray.mk (Array.replicate zeros 0)
    ++ ByteArray.mk ((Array.range lenSize).map fun i => UInt8.ofNat (bits >>> (8 * (lenSize - 1 - i))))

/-- Inlined, like `compress` and each member's `params`, so that the word
operations and rotation amounts compile to constants: `@[specialize]` alone
leaves them as runtime `Nat` conversions and is over twice as slow. -/
@[inline] def hash (P : Params W) (msg : ByteArray) : ByteArray := Id.run do
  let bytes := Word.bytes W
  let block := 16 * bytes
  let b := pad bytes msg
  let mut st := P.h0
  for i in [0:b.size / block] do
    st := compress P st b (block * i)
  let mut out := ByteArray.empty
  for x in st do
    for j in [0:bytes] do
      out := out.push (UInt8.ofNat (Word.toNat x >>> (8 * (bytes - 1 - j))))
  return out

end Svm.Crypto.Sha2
