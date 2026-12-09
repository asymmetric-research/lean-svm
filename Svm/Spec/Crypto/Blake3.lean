/-!
# BLAKE3

The unkeyed hash with extendable output, as specified in the BLAKE3 paper
(O'Connor, Aumasson, Neves, Wilcox-O'Hearn).  Firedancer: `src/ballet/blake3`.

The input is split into 1024-byte chunks, each hashed in 64-byte blocks;
chunk values are combined in a binary tree whose left subtrees are full.
The root node can be squeezed for any number of output bytes.
-/

namespace Svm.Crypto.Blake3

def iv : Vector UInt32 8 :=
  #v[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

def msgPermutation : Vector (Fin 16) 16 := #v[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def flagChunkStart : UInt32 := 1
def flagChunkEnd : UInt32 := 2
def flagParent : UInt32 := 4
def flagRoot : UInt32 := 8

/-- Bytes per block. -/
def blockLen : Nat := 64
/-- Bytes per chunk. -/
def chunkLen : Nat := 1024

@[inline] def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The quarter round on words `a`, `b`, `c`, `d` of the state. The indices
are checked against the state size where the round is applied. -/
@[inline] def g (s : Vector UInt32 16) (a b c d : Nat) (mx my : UInt32)
    (ha : a < 16 := by decide) (hb : b < 16 := by decide)
    (hc : c < 16 := by decide) (hd : d < 16 := by decide) : Vector UInt32 16 :=
  let sa := s[a] + s[b] + mx
  let sd := rotr (s[d] ^^^ sa) 16
  let sc := s[c] + sd
  let sb := rotr (s[b] ^^^ sc) 12
  let sa := sa + sb + my
  let sd := rotr (sd ^^^ sa) 8
  let sc := sc + sd
  let sb := rotr (sb ^^^ sc) 7
  (((s.set a sa).set b sb).set c sc).set d sd

def round (s m : Vector UInt32 16) : Vector UInt32 16 :=
  let s := g s 0 4 8 12 m[0] m[1]
  let s := g s 1 5 9 13 m[2] m[3]
  let s := g s 2 6 10 14 m[4] m[5]
  let s := g s 3 7 11 15 m[6] m[7]
  let s := g s 0 5 10 15 m[8] m[9]
  let s := g s 1 6 11 12 m[10] m[11]
  let s := g s 2 7 8 13 m[12] m[13]
  g s 3 4 9 14 m[14] m[15]

def permute (m : Vector UInt32 16) : Vector UInt32 16 := msgPermutation.map (m[·])

/-- The compression function: 16 output words from a chaining value, a
block of 16 words, the chunk counter (or output block counter), the number
of input bytes in the block, and the domain flags. -/
def compress (cv : Vector UInt32 8) (block : Vector UInt32 16) (counter : Nat) (len flags : UInt32) :
    Vector UInt32 16 :=
  let init : Vector UInt32 16 := cv ++ iv.take 4 ++
    #v[UInt32.ofNat (counter % 2 ^ 32), UInt32.ofNat (counter / 2 ^ 32 % 2 ^ 32), len, flags]
  let (s, _) := (List.range 7).foldl (init := (init, block)) fun (s, m) i =>
    let s := round s m
    (s, if i < 6 then permute m else m)
  Vector.ofFn fun (i : Fin 16) =>
    if h : i.val < 8 then s[i.val] ^^^ s[i.val + 8] else s[i.val] ^^^ cv[i.val - 8]

/-- Sixteen little-endian words from up to 64 bytes at `off`, zero padded. -/
def blockWords (b : ByteArray) (off len : Nat) : Vector UInt32 16 :=
  (Vector.range 16).map fun w =>
    (List.range 4).foldl (init := (0 : UInt32)) fun acc k =>
      let i := 4 * w + k
      if i < len then acc ||| ((b.get! (off + i)).toUInt32 <<< (UInt32.ofNat (8 * k))) else acc

/-- A node of the tree before its final compression, which yields either
its chaining value or, for the root, the output. -/
structure Output where
  cv : Vector UInt32 8
  block : Vector UInt32 16
  counter : Nat
  len : UInt32
  flags : UInt32

def Output.chainingValue (o : Output) : Vector UInt32 8 :=
  (compress o.cv o.block o.counter o.len o.flags).take 8

def wordsToBytes (ws : Vector UInt32 16) : ByteArray :=
  ws.foldl (fun acc (w : UInt32) =>
    (((acc.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8) ByteArray.empty

/-- `n` output bytes of the root node. -/
def Output.rootBytes (o : Output) (n : Nat) : ByteArray :=
  let blocks := (List.range ((n + blockLen - 1) / blockLen)).foldl (init := ByteArray.empty)
    fun acc i => acc ++ wordsToBytes (compress o.cv o.block i o.len (o.flags ||| flagRoot))
  blocks.extract 0 n

/-- The node of one chunk: `len ≤ 1024` bytes of `b` at `off`. -/
def chunkOutput (b : ByteArray) (off len counter : Nat) : Output :=
  let nblocks := max 1 ((len + blockLen - 1) / blockLen)
  let cv := (List.range (nblocks - 1)).foldl (init := iv) fun cv i =>
    (compress cv (blockWords b (off + blockLen * i) blockLen) counter (UInt32.ofNat blockLen)
      (if i = 0 then flagChunkStart else 0)).take 8
  let last := blockLen * (nblocks - 1)
  { cv, block := blockWords b (off + last) (len - last), counter
    len := UInt32.ofNat (len - last)
    flags := (if nblocks = 1 then flagChunkStart else 0) ||| flagChunkEnd }

/-- Bytes in the left subtree of an input of more than one chunk: the
largest power-of-two number of chunks that leaves at least one byte. -/
def leftLen (len : Nat) : Nat := chunkLen * 2 ^ Nat.log2 ((len - 1) / chunkLen)

/-- The node of a subtree covering `len` bytes at `off`, whose first chunk
has number `counter`.  `fuel` bounds the tree depth. -/
def subtree : Nat → ByteArray → Nat → Nat → Nat → Output
  | 0, b, off, len, counter => chunkOutput b off (min len chunkLen) counter
  | fuel + 1, b, off, len, counter =>
    if len ≤ chunkLen then chunkOutput b off len counter
    else
      let l := leftLen len
      let left := (subtree fuel b off l counter).chainingValue
      let right := (subtree fuel b (off + l) (len - l) (counter + l / chunkLen)).chainingValue
      { cv := iv, block := left ++ right, counter := 0, len := UInt32.ofNat blockLen
        flags := flagParent }

/-- BLAKE3 with `n` bytes of output. -/
def hashXof (input : ByteArray) (n : Nat) : ByteArray :=
  (subtree 64 input 0 input.size 0).rootBytes n

/-- The 32-byte BLAKE3 hash. -/
def hash (input : ByteArray) : ByteArray := hashXof input 32

end Svm.Crypto.Blake3
