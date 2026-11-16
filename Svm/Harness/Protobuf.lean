/-!
# Minimal protobuf wire-format reader

Enough to read solfuzz fixtures (`protosol` messages).  A message is
decoded into its list of (field number, value) pairs; typed accessors pick
fields out by number.  Varint and fixed-width scalars are both exposed as
`Nat`, so the reader does not need the schema's exact scalar types.
-/

namespace Svm.Harness.Pb

inductive Val where
  | num (n : Nat)
  | bytes (b : ByteArray)

abbrev Msg := Array (Nat × Val)

partial def readVarint (b : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  let rec go (pos shift acc : Nat) : Option (Nat × Nat) :=
    if pos ≥ b.size then none
    else
      let x := (b.get! pos).toNat
      let acc := acc + (x % 128) * 2 ^ shift
      if x < 128 then some (acc, pos + 1) else go (pos + 1) (shift + 7) acc
  go pos 0 0

def readLE (b : ByteArray) (pos n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + (b.get! (pos + i)).toNat * 2 ^ (8 * i)) 0

partial def decode (b : ByteArray) : Option Msg :=
  let rec go (pos : Nat) (acc : Msg) : Option Msg :=
    if pos ≥ b.size then some acc
    else do
      let (key, pos) ← readVarint b pos
      let field := key / 8
      match key % 8 with
      | 0 => let (v, pos) ← readVarint b pos; go pos (acc.push (field, .num v))
      | 1 => if pos + 8 > b.size then none else go (pos + 8) (acc.push (field, .num (readLE b pos 8)))
      | 2 =>
        let (len, pos) ← readVarint b pos
        if pos + len > b.size then none
        else go (pos + len) (acc.push (field, .bytes (b.extract pos (pos + len))))
      | 5 => if pos + 4 > b.size then none else go (pos + 4) (acc.push (field, .num (readLE b pos 4)))
      | _ => none
  go 0 #[]

namespace Msg

/-- Last scalar value of a field, 0 if absent (proto3 default). -/
def nat (m : Msg) (field : Nat) : Nat :=
  m.foldl (fun acc (f, v) => if f == field then (match v with | .num n => n | _ => acc) else acc) 0

def bool (m : Msg) (field : Nat) : Bool := m.nat field != 0

def bytes? (m : Msg) (field : Nat) : Option ByteArray :=
  m.foldl (fun acc (f, v) => if f == field then (match v with | .bytes b => some b | _ => acc) else acc)
    none

def bytes (m : Msg) (field : Nat) : ByteArray := (m.bytes? field).getD ByteArray.empty

def has (m : Msg) (field : Nat) : Bool := m.any fun (f, _) => f == field

/-- A singular sub-message (empty if absent). -/
def sub (m : Msg) (field : Nat) : Option Msg :=
  match m.bytes? field with
  | some b => decode b
  | none => some #[]

/-- Repeated sub-messages. -/
def subs (m : Msg) (field : Nat) : Option (Array Msg) :=
  m.foldlM (init := #[]) fun acc (f, v) =>
    if f == field then
      match v with
      | .bytes b => (decode b).map acc.push
      | _ => none
    else some acc

/-- Repeated fixed64, packed or not. -/
def fixed64s (m : Msg) (field : Nat) : Array Nat :=
  m.foldl (init := #[]) fun acc (f, v) =>
    if f == field then
      match v with
      | .num n => acc.push n
      | .bytes b => (List.range (b.size / 8)).foldl (fun acc i => acc.push (readLE b (8 * i) 8)) acc
    else acc

/-- Repeated bytes fields. -/
def bytesAll (m : Msg) (field : Nat) : Array ByteArray :=
  m.filterMap fun (f, v) => if f == field then (match v with | .bytes b => some b | _ => none) else none

/-- Repeated varint scalars, packed or not. -/
def varints (m : Msg) (field : Nat) : Array Nat :=
  m.foldl (init := #[]) fun acc (f, v) =>
    if f == field then
      match v with
      | .num n => acc.push n
      | .bytes b => Id.run do
        let mut acc := acc
        let mut pos := 0
        for _ in [0:b.size] do
          if pos ≥ b.size then break
          match readVarint b pos with
          | some (x, p) => acc := acc.push x; pos := p
          | none => break
        return acc
    else acc

end Msg
end Svm.Harness.Pb
