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

/-- The value that fills `d` exactly: no bytes may follow it. -/
def decodeExact (c : Codec α) (d : ByteArray) : Option α :=
  (c.dec { b := d }).bind fun w => if w.2.pos = d.size then some w.1 else none

/-- The value of a `width`-byte piece at `pos`, reading bytes past the end as
zeros like `loadLE`, for readers that check their bounds beforehand;
`default` if `c` rejects the bytes. -/
def readAt [Inhabited α] (c : Codec α) (width : Nat) (d : ByteArray) (pos : Nat) : α :=
  let d := if pos + width ≤ d.size then d else d ++ Bytes.zeros (pos + width - d.size)
  match c.dec { b := d, pos } with
  | some (x, _) => x
  | none => default

/-! ## Single fields -/

/-- A little-endian unsigned integer of `n` bytes, read in place. -/
@[inline] def uint (n : Nat) : Codec Nat := ⟨Bytes.le n, (·.uint n)⟩

def u8 : Codec Nat := uint 1
def u16 : Codec Nat := uint 2
def u32 : Codec Nat := uint 4
def u64 : Codec Nat := uint 8
def u128 : Codec Nat := uint 16

@[inline] def key : Codec Pubkey := ⟨Pubkey.bytes, Rd.key⟩

/-- `n` raw bytes, such as a hash. -/
@[inline] def bytes (n : Nat) : Codec ByteArray := ⟨id, (·.take n)⟩

/-- One byte, 0 or 1. -/
@[inline] def bool : Codec Bool := ⟨fun b => ⟨#[if b then 1 else 0]⟩, Rd.flag⟩

/-- No bytes: the data of a variant that has none. -/
@[inline] def unit : Codec Unit := ⟨fun () => .empty, fun r => some ((), r)⟩

/-- One raw byte. -/
@[inline] def byte : Codec UInt8 :=
  ⟨fun x => ⟨#[x]⟩, fun r => if r.pos + 1 > r.b.size then none else some (r.b.get! r.pos, { r with pos := r.pos + 1 })⟩

/-- `n` bytes whose contents are not kept; written as zeros. -/
@[inline] def skip (n : Nat) : Codec Unit :=
  ⟨fun () => Bytes.zeros n, fun r => if r.pos + n > r.b.size then none else some ((), { r with pos := r.pos + n })⟩

/-- The bytes up to the end of the data, such as an account's unused tail. -/
@[inline] def rest : Codec ByteArray := ⟨id, fun r => some (r.b.extract r.pos r.b.size, { r with pos := r.b.size })⟩

/-- Two values, one after the other. -/
@[inline] def prod (a : Codec α) (b : Codec β) : Codec (α × β) where
  enc p := a.enc p.1 ++ b.enc p.2
  dec r := do
    let (x, r) ← a.dec r
    let (y, r) ← b.dec r
    return ((x, y), r)

/-- `c`, accepting only the values that satisfy `p`. -/
@[inline] def filter (c : Codec α) (p : α → Bool) : Codec α where
  enc := c.enc
  dec r := do
    let (x, r) ← c.dec r
    if p x then return (x, r) else none

/-- Values of another type, converted to and from those that `c` writes. -/
@[inline] def map (f : α → β) (g : β → α) (c : Codec α) : Codec β :=
  ⟨fun y => c.enc (g y), fun r => (c.dec r).map fun w => (f w.1, w.2)⟩

/-- `c`, then bytes that are not kept, which `s` reads and writes. -/
@[inline] def followedBy (c : Codec α) (s : Codec Unit) : Codec α := (c.prod s).map (·.1) (·, ())

/-- A two's complement `i64`. -/
def i64 : Codec Int64 := u64.map (fun n => (UInt64.ofNat n).toInt64) (·.toUInt64.toNat)

/-- No bytes, read as `x`. -/
@[inline] def const (x : α) : Codec α := ⟨fun _ => .empty, fun r => some (x, r)⟩

/-- A value that is there exactly when `present`, as a flag elsewhere says. -/
@[inline] def when (present : Bool) (c : Codec α) : Codec (Option α) :=
  ⟨fun | some x => c.enc x | none => .empty,
   fun r => if present then (c.dec r).map fun w => (some w.1, w.2) else some (none, r)⟩

/-- A discriminant that must be `n`: a view of one variant of an enum. -/
@[inline] def tag (c : Codec Nat) (n : Nat) : Codec Unit := (c.filter (· == n)).map (fun _ => ()) fun () => n

/-! ## Sequences -/

/-- `n` values, one after another. -/
@[inline] def many (n : Nat) (c : Codec α) : Codec (Array α) :=
  ⟨fun xs => xs.foldl (fun b x => b ++ c.enc x) .empty, Rd.many c.dec n⟩

/-- A bincode `Vec`: its `u64` length, at most `max`, then the values. -/
@[inline] def vec (max : Nat) (c : Codec α) : Codec (Array α) :=
  ⟨fun xs => u64.enc xs.size ++ (many xs.size c).enc xs, Rd.vec max c.dec⟩

/-- A byte string after its length in `unit`-byte words, written with `len`. -/
@[inline] def sized (len : Codec Nat) (unit : Nat) : Codec ByteArray :=
  ⟨fun x => len.enc (x.size / unit) ++ x, fun r => (len.dec r).bind fun w => w.2.take (w.1 * unit)⟩

/-- A bincode `String`: its `u64` length, then UTF-8 bytes. -/
@[inline] def str : Codec ByteArray := ⟨fun s => u64.enc s.size ++ s, Rd.str⟩

/-! ## Compact integers -/

/-- LEB128: seven bits per byte, low bits first, the top bit set on every
byte but the last, in the fewest bytes. -/
def leb128 (n : Nat) : ByteArray :=
  if _ : n < 0x80 then ⟨#[n.toUInt8]⟩ else ⟨#[(n % 0x80 + 0x80).toUInt8]⟩ ++ leb128 (n / 0x80)
termination_by n
decreasing_by omega

/-- A LEB128 `u64`. -/
def varint : Codec Nat := ⟨leb128, Rd.varint⟩

/-- The transaction format's compact `u16`: seven bits per byte, low bits
first, in at most three bytes. -/
def compactU16 : Codec Nat where
  enc n :=
    if n < 128 then Bytes.le 1 n
    else if n < 16384 then Bytes.le 1 (n ||| 128) ++ Bytes.le 1 (n >>> 7)
    else Bytes.le 1 (n ||| 128) ++ Bytes.le 1 ((n >>> 7) ||| 128) ++ Bytes.le 1 (n >>> 14)
  dec := Rd.compactU16

/-- A `short_vec`: its compact-`u16` length, at most `max`, then the values. -/
@[inline] def shortVec (max : Nat) (c : Codec α) : Codec (Array α) :=
  ⟨fun xs => compactU16.enc xs.size ++ (many xs.size c).enc xs,
   fun r => (compactU16.dec r).bind fun w => if w.1 > max then none else Rd.many c.dec w.1 w.2⟩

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
@[inline] def variants (tag : Codec Nat) (vs : List (Variant α)) : Codec α where
  enc v := (vs.findSome? fun c => (c.match? v).map fun x => tag.enc c.tag ++ c.payload.enc x).getD .empty
  dec r := do
    let (t, r) ← tag.dec r
    match vs.find? (·.tag == t) with
    | none => none
    | some c =>
      let (x, r) ← c.payload.dec r
      return (c.build x, r)

/-- `variant tag payload C x₁ … xₙ`: the variant of the constructor `C` with
fields `x₁ … xₙ`: `tag`, then `payload`, which holds the fields as `C` takes
them (one field as itself, several as nested pairs, none as `()`). -/
scoped syntax "variant " term:max term:max term:max (ppSpace ident)* : term

macro_rules
  | `(variant $tag $payload $c) =>
    `((⟨$tag, $payload, fun () => $c, fun | $c => some () | _ => none⟩ : Variant _))
  | `(variant $tag $payload $c $x) =>
    `((⟨$tag, $payload, fun $x => $c $x, fun | $c $x => some $x | _ => none⟩ : Variant _))
  | `(variant $tag $payload $c $x $xs*) =>
    `((⟨$tag, $payload, fun ($x, $xs,*) => $c $x $xs*, fun | $c $x $xs* => some ($x, $xs,*) | _ => none⟩ :
      Variant _))

/-- An enum of two variants: 0 without data and 1 with a value. -/
@[inline] def optional (tag : Codec Nat) (c : Codec α) : Codec (Option α) :=
  variants tag [⟨0, unit, fun () => none, fun | none => some () | some _ => none⟩, ⟨1, c, some, id⟩]

/-- A bincode `Option`. -/
@[inline] def option (c : Codec α) : Codec (Option α) := optional u8 c

/-! ## Records -/

/-- Part of a record `s`: the bytes of some of its fields, and the value read
back from them.  A record is written field by field in `do` notation. -/
structure Fields (s a : Type) where
  enc : s → ByteArray × a
  dec : Rd → Option (a × Rd)

@[always_inline, inline] protected def Fields.pure (x : a) : Fields s a :=
  ⟨fun _ => (.empty, x), fun r => some (x, r)⟩

@[always_inline, inline] protected def Fields.bind (p : Fields s a) (f : a → Fields s b) : Fields s b where
  enc v := let w := p.enc v; let w' := (f w.2).enc v; (w.1 ++ w'.1, w'.2)
  dec r := (p.dec r).bind fun w => (f w.1).dec w.2

@[always_inline] instance : Monad (Fields s) where
  pure := Fields.pure
  bind := Fields.bind

/-- The field `get` of the record, written with `c`. -/
@[inline] def field (get : s → a) (c : Codec a) : Fields s a := ⟨fun v => (c.enc (get v), get v), c.dec⟩

/-- A record, from its fields in the order they are written. -/
@[inline] def record (p : Fields s s) : Codec s := ⟨fun v => (p.enc v).1, p.dec⟩

end Codec
end Svm.Bincode
