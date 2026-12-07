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

/-- Stateful byte reader, advancing a cursor on success and failing with
`none` on malformed or truncated input. -/
abbrev Read := StateT Rd Option

namespace Rd

def take (r : Rd) (n : Nat) : Option (ByteArray × Rd) :=
  if r.pos + n > r.b.size then none else some (r.b.extract r.pos (r.pos + n), { r with pos := r.pos + n })

/-- A little-endian unsigned integer of `n` bytes, read in place. -/
def uint (r : Rd) (n : Nat) : Option (Nat × Rd) :=
  if r.pos + n > r.b.size then none else some (loadLE r.b r.pos n, { r with pos := r.pos + n })

def u8 : Read Nat := (·.uint 1)
def u16 : Read Nat := (·.uint 2)
def u32 : Read Nat := (·.uint 4)
def u64 : Read Nat := (·.uint 8)

/-- Solana short-vec length; reject aliases and u16 overflow. -/
def compactU16 : Read Nat := do
  let a ← u8
  if a < 128 then return a
  let b ← u8
  guard (b ≠ 0)
  if b < 128 then return a % 128 + 128 * b
  let c ← u8
  guard (0 < c ∧ c ≤ 3)
  return a % 128 + 128 * (b % 128) + 16384 * c

/-- A LEB128 `u64` of at most ten bytes, without truncated bits or a
trailing zero byte. -/
def varint : Read Nat := go 10 0 0
where
  go : Nat → Nat → Nat → Read Nat
    | 0, _, _ => failure
    | fuel + 1, val, shift => do
      let byte ← u8
      let val := (val ||| ((byte &&& 0x7f) <<< shift)) % 2 ^ 64
      if byte &&& 0x80 == 0 then
        if val >>> shift != byte then failure
        if byte == 0 && shift != 0 then failure
        return val
      else if shift + 7 ≥ 64 then failure
      else go fuel val (shift + 7)

def key : Read Pubkey := do
  let x ← (·.take 32)
  StateT.lift (Pubkey.ofBytes? x)

/-- A bincode `String`: u64 length, then UTF-8 bytes. -/
def str : Read ByteArray := do
  let n ← u64
  let s ← (·.take n)
  if s.size > 0 && !s.validateUTF8 then failure
  return s

/-- A bincode `bool` or `Option` tag: only 0 and 1 are accepted. -/
def flag : Read Bool := do
  let x ← u8
  if x > 1 then failure
  return (x == 1)

/-- `n` items in sequence. -/
@[specialize] def many (item : Read α) : Nat → Read (Array α)
  | 0 => pure #[]
  | n + 1 => do
    let xs ← many item n
    let x ← item
    return xs.push x

/-- A `u64` length of at most `max`, then that many items. -/
@[specialize] def vec (max : Nat) (item : Read α) : Read (Array α) := do
  let n ← u64
  if n > max then failure else many item n

end Rd
end Svm.Bincode
