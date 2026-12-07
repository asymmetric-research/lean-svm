import Svm.Spec.Bytes

/-!
# Keccak-256

The original Keccak padding (0x01), as used by Ethereum and by Solana's
`sol_keccak256`; not NIST SHA3-256.  Firedancer: `src/ballet/keccak256`.
-/

namespace Svm.Crypto.Keccak256

def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Rotation offset of lane `x + 5*y`. -/
def rotations : Array UInt64 := #[
  0x0, 0x1, 0x3e, 0x1c, 0x1b,
  0x24, 0x2c, 0x6, 0x37, 0x14,
  0x3, 0xa, 0x2b, 0x19, 0x27,
  0x29, 0x2d, 0xf, 0x15, 0x8,
  0x12, 0x2, 0x3d, 0x38, 0xe]

@[inline] def rotl (x : UInt64) (n : UInt64) : UInt64 :=
  if n == 0 then x else (x <<< n) ||| (x >>> (64 - n))

/-- Keccak-f[1600] on 25 lanes indexed `x + 5*y`. -/
def permute (st : Array UInt64) : Array UInt64 := Id.run do
  let mut a := st
  for rnd in [0:24] do
    -- theta
    let mut c : Array UInt64 := Array.replicate 5 0
    for x in [0:5] do
      c := c.set! x (a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!)
    for x in [0:5] do
      let d := c[(x + 4) % 5]! ^^^ rotl c[(x + 1) % 5]! 1
      for y in [0:5] do
        a := a.set! (x + 5 * y) (a[x + 5 * y]! ^^^ d)
    -- rho and pi
    let mut b : Array UInt64 := Array.replicate 25 0
    for x in [0:5] do
      for y in [0:5] do
        b := b.set! (y + 5 * ((2 * x + 3 * y) % 5)) (rotl a[x + 5 * y]! rotations[x + 5 * y]!)
    -- chi
    for x in [0:5] do
      for y in [0:5] do
        a := a.set! (x + 5 * y)
          (b[x + 5 * y]! ^^^ ((~~~b[(x + 1) % 5 + 5 * y]!) &&& b[(x + 2) % 5 + 5 * y]!))
    -- iota
    a := a.set! 0 (a[0]! ^^^ roundConstants[rnd]!)
  return a

/-- Rate in bytes for a 256-bit digest. -/
def rate : Nat := 136

def hash (msg : ByteArray) : ByteArray := Id.run do
  -- pad10*1 with Keccak's domain byte 0x01
  let b := msg.push 0x01
  let b := b ++ Bytes.zeros ((rate - b.size % rate) % rate)
  let b := b.set! (b.size - 1) (b.get! (b.size - 1) ||| 0x80)
  let mut st : Array UInt64 := Array.replicate 25 0
  for blk in [0:b.size / rate] do
    for i in [0:rate / 8] do
      let mut lane : UInt64 := 0
      for j in [0:8] do
        lane := lane ||| ((b.get! (rate * blk + 8 * i + j)).toUInt64 <<< (8 * j).toUInt64)
      st := st.set! i (st[i]! ^^^ lane)
    st := permute st
  let mut out := ByteArray.empty
  for i in [0:4] do
    for j in [0:8] do
      out := out.push (st[i]! >>> (8 * j).toUInt64).toUInt8
  return out

end Svm.Crypto.Keccak256
