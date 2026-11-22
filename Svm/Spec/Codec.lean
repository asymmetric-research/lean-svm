import Svm.Spec.Bincode

/-!
# Bincode codecs

A `Codec` is the bincode wire format of a type: how a value is written and
how one is read back.  A type's codec is put together once from the pieces
below, and its encoder and decoder both come from it.  `Svm.Proof.Codec`
proves that every piece reads back what it writes.

Encoders write the low bytes of a number and write byte strings as they are;
the round-trip theorems state the ranges and lengths for which a value reads
back unchanged.
-/

namespace Svm.Bincode

/-- How a value of `α` is written, and how one is read at a reader's position. -/
structure Codec (α : Type) where
  enc : α → ByteArray
  dec : Rd → Option (α × Rd)

namespace Codec

/-- The value at the start of `d`; any bytes after it are ignored. -/
def decode (c : Codec α) (d : ByteArray) : Option α :=
  (c.dec { b := d }).map (·.1)

/-! ## Single fields -/

/-- A little-endian unsigned integer of `n` bytes. -/
def uint (n : Nat) : Codec Nat where
  enc := Bytes.le n
  dec r := (r.take n).map fun (x, r) => (loadLE x 0 n, r)

def u8 : Codec Nat := uint 1
def u16 : Codec Nat := uint 2
def u32 : Codec Nat := uint 4
def u64 : Codec Nat := uint 8
def u128 : Codec Nat := uint 16

def key : Codec Pubkey := ⟨Pubkey.bytes, Rd.key⟩

/-- `n` raw bytes, such as a hash. -/
def bytes (n : Nat) : Codec ByteArray := ⟨id, (·.take n)⟩

/-- One byte, 0 or 1. -/
def bool : Codec Bool := ⟨fun b => ⟨#[if b then 1 else 0]⟩, Rd.flag⟩

/-- No bytes: the data of a variant that has none. -/
def unit : Codec Unit := ⟨fun () => .empty, fun r => some ((), r)⟩

/-- Two values, one after the other. -/
def prod (a : Codec α) (b : Codec β) : Codec (α × β) where
  enc p := a.enc p.1 ++ b.enc p.2
  dec r := do
    let (x, r) ← a.dec r
    let (y, r) ← b.dec r
    return ((x, y), r)

/-- `c`, accepting only the values that satisfy `p`. -/
def filter (c : Codec α) (p : α → Bool) : Codec α where
  enc := c.enc
  dec r := do
    let (x, r) ← c.dec r
    if p x then return (x, r) else none

/-! ## Enums -/

/-- One variant of an enum: its tag, the codec of its data, how the value is
built from the data and how the value is recognised and its data recovered. -/
structure Variant (α : Type) where
  {β : Type}
  tag : Nat
  payload : Codec β
  build : β → α
  match? : α → Option β

/-- An enum: the tag of the value's variant, then the variant's data.  A tag
that no variant has does not decode; a value that no variant recognises
writes nothing. -/
def variants (tag : Codec Nat) (vs : List (Variant α)) : Codec α where
  enc v := (vs.findSome? fun c => (c.match? v).map fun x => tag.enc c.tag ++ c.payload.enc x).getD .empty
  dec r := do
    let (t, r) ← tag.dec r
    match vs.find? (·.tag == t) with
    | none => none
    | some c =>
      let (x, r) ← c.payload.dec r
      return (c.build x, r)

/-- An enum of two variants: 0 without data and 1 with a value. -/
def optional (tag : Codec Nat) (c : Codec α) : Codec (Option α) :=
  variants tag [⟨0, unit, fun () => none, fun | none => some () | some _ => none⟩, ⟨1, c, some, id⟩]

/-- A bincode `Option`. -/
def option (c : Codec α) : Codec (Option α) := optional u8 c

/-! ## Records -/

/-- Part of a record `s`: the bytes of some of its fields, and the value read
back from them.  A record is written field by field in `do` notation. -/
structure Fields (s a : Type) where
  enc : s → ByteArray × a
  dec : Rd → Option (a × Rd)

instance : Monad (Fields s) where
  pure x := ⟨fun _ => (.empty, x), fun r => some (x, r)⟩
  bind p f := {
    enc := fun v => let w := p.enc v; let w' := (f w.2).enc v; (w.1 ++ w'.1, w'.2)
    dec := fun r => (p.dec r).bind fun w => (f w.1).dec w.2 }

/-- The field `get` of the record, written with `c`. -/
def field (get : s → a) (c : Codec a) : Fields s a := ⟨fun v => (c.enc (get v), get v), c.dec⟩

/-- A record, from its fields in the order they are written. -/
def record (p : Fields s s) : Codec s := ⟨fun v => (p.enc v).1, p.dec⟩

end Codec
end Svm.Bincode
