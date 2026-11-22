import Svm.Spec.Runtime.Pubkey
import Svm.Spec.Sbpf.Memory

/-! # Shared bincode reader

Reads advance a cursor on success and return `none` on malformed or
truncated fields.  Each decoder chooses its input slice and field limits.
-/

namespace Svm.Bincode

structure Rd where
  b : ByteArray
  pos : Nat := 0

namespace Rd

def take (r : Rd) (n : Nat) : Option (ByteArray × Rd) :=
  if r.pos + n > r.b.size then none else some (r.b.extract r.pos (r.pos + n), { r with pos := r.pos + n })

/-- A little-endian unsigned integer of `n` bytes, read in place. -/
def uint (r : Rd) (n : Nat) : Option (Nat × Rd) :=
  if r.pos + n > r.b.size then none else some (loadLE r.b r.pos n, { r with pos := r.pos + n })

def u8 (r : Rd) : Option (Nat × Rd) := r.uint 1
def u16 (r : Rd) : Option (Nat × Rd) := r.uint 2
def u32 (r : Rd) : Option (Nat × Rd) := r.uint 4
def u64 (r : Rd) : Option (Nat × Rd) := r.uint 8

/-- Solana short-vec length; reject aliases and u16 overflow. -/
def compactU16 (r : Rd) : Option (Nat × Rd) := do
  let (a, r) ← r.u8
  if a < 128 then return (a, r)
  let (b, r) ← r.u8
  guard (b ≠ 0)
  if b < 128 then return (a % 128 + 128 * b, r)
  let (c, r) ← r.u8
  guard (0 < c ∧ c ≤ 3)
  return (a % 128 + 128 * (b % 128) + 16384 * c, r)

/-- A LEB128 `u64` of at most ten bytes, without truncated bits or a
trailing zero byte. -/
def varint (r : Rd) : Option (Nat × Rd) := go 10 r 0 0
where
  go : Nat → Rd → Nat → Nat → Option (Nat × Rd)
    | 0, _, _, _ => none
    | fuel + 1, r, val, shift => do
      let (byte, r) ← r.u8
      let val := (val ||| ((byte &&& 0x7f) <<< shift)) % 2 ^ 64
      if byte &&& 0x80 == 0 then
        if val >>> shift != byte then none
        if byte == 0 && shift != 0 then none
        return (val, r)
      else if shift + 7 ≥ 64 then none
      else go fuel r val (shift + 7)

def key (r : Rd) : Option (Pubkey × Rd) := do
  let (x, r) ← r.take 32
  return (← Pubkey.ofBytes? x, r)

/-- A bincode `String`: u64 length, then UTF-8 bytes. -/
def str (r : Rd) : Option (ByteArray × Rd) := do
  let (n, r) ← r.u64
  let (s, r) ← r.take n
  if s.size > 0 && !s.validateUTF8 then none
  return (s, r)

/-- A bincode `bool` or `Option` tag: only 0 and 1 are accepted. -/
def flag (r : Rd) : Option (Bool × Rd) := do
  let (x, r) ← r.u8
  if x > 1 then none
  return (x == 1, r)

/-- `n` items in sequence. -/
@[specialize] def many (item : Rd → Option (α × Rd)) : Nat → Rd → Option (Array α × Rd)
  | 0, r => some (#[], r)
  | n + 1, r => do
    let (xs, r) ← many item n r
    let (x, r) ← item r
    return (xs.push x, r)

/-- A `u64` length of at most `max`, then that many items. -/
@[specialize] def vec (max : Nat) (item : Rd → Option (α × Rd)) (r : Rd) : Option (Array α × Rd) := do
  let (n, r) ← r.u64
  if n > max then none
  many item n r

/-- `Option<u64>`. -/
def optU64 (r : Rd) : Option (Option Nat × Rd) := do
  let (some?, r) ← r.flag
  if !some? then return (none, r)
  let (x, r) ← r.u64
  return (some x, r)

end Rd
end Svm.Bincode
