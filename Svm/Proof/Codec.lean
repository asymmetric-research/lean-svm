import Svm.Proof.Memory
import Svm.Spec.Codec

/-!
# Codecs read back what they write

`Codec.Reads c v`: wherever the bytes `c.enc v` are in a buffer, decoding
there with `c` gives back `v` and stops right after them.  Each piece of
`Svm.Spec.Codec` reads back every value it can represent, and records and
enums read back whatever their parts do.  The `_dec` lemmas say what the
pieces read from arbitrary bytes.
-/

namespace Svm

theorem Bytes.le_size (n v : Nat) : (Bytes.le n v).size = n := by
  simp [Bytes.le, Bytes.zeros, Bytes.size_mk]

theorem Pubkey.ofBytes?_bytes (k : Pubkey) : Pubkey.ofBytes? k.bytes = some k := by
  simp [Pubkey.ofBytes?, k.size_eq]

namespace Bincode

namespace Rd

theorem take_eq (b : ByteArray) (pos n : Nat) :
    Rd.take { b, pos } n =
      if b.size < pos + n then none else some (b.extract pos (pos + n), { b, pos := pos + n }) := rfl

/-- Taking the `n` bytes that are at the position. -/
theorem take_bytesAt {b x : ByteArray} {pos n : Nat} (h : BytesAt b pos x) (hn : x.size = n) :
    Rd.take { b, pos } n = some (x, { b, pos := pos + n }) := by
  subst hn
  simp only [take_eq, Nat.not_lt.mpr h.fits, ite_false, h.extract]

end Rd

namespace Codec

/-- `c` reads `v` back from wherever its bytes are, and stops right after them. -/
def Reads (c : Codec α) (v : α) : Prop :=
  ∀ (b : ByteArray) (pos : Nat), BytesAt b pos (c.enc v) →
    c.dec { b, pos } = some (v, { b, pos := pos + (c.enc v).size })

/-- A value decodes from its encoding, whatever follows it. -/
theorem decode_append {c : Codec α} {v : α} (h : c.Reads v) (rest : ByteArray) :
    c.decode (c.enc v ++ rest) = some v := by
  simp only [decode, h _ 0 (BytesAt.left _ rest), Option.map_some]

/-! ## How the pieces are written and read -/

theorem u8_dec : u8.dec = Rd.u8 := rfl
theorem u32_dec : u32.dec = Rd.u32 := rfl
theorem u64_dec : u64.dec = Rd.u64 := rfl
theorem key_dec_eq : key.dec = Rd.key := rfl
theorem bytes_dec (n : Nat) (r : Rd) : (bytes n).dec r = r.take n := rfl

theorem prod_enc (a : Codec α) (b : Codec β) (x : α) (y : β) : (prod a b).enc (x, y) = a.enc x ++ b.enc y := rfl

theorem prod_dec (a : Codec α) (b : Codec β) (r : Rd) :
    (prod a b).dec r = (a.dec r).bind fun w => (b.dec w.2).bind fun w' => some ((w.1, w'.1), w'.2) := rfl

theorem filter_dec (c : Codec α) (p : α → Bool) (r : Rd) :
    (c.filter p).dec r = (c.dec r).bind fun w => if p w.1 then some w else none := rfl

theorem variants_dec (tag : Codec Nat) (vs : List (Variant α)) (r : Rd) :
    (variants tag vs).dec r = (tag.dec r).bind fun w =>
      match vs.find? (·.tag == w.1) with
      | none => none
      | some c => (c.payload.dec w.2).bind fun w' => some (c.build w'.1, w'.2) := rfl

theorem optional_enc_none (tag : Codec Nat) (c : Codec α) : (optional tag c).enc none = tag.enc 0 :=
  ByteArray.append_empty

theorem optional_enc_some (tag : Codec Nat) (c : Codec α) (x : α) :
    (optional tag c).enc (some x) = tag.enc 1 ++ c.enc x := rfl

/-- An `optional` reads its tag, then a value if the tag is 1. -/
theorem optional_dec (tag : Codec Nat) (c : Codec α) (r : Rd) :
    (optional tag c).dec r = (tag.dec r).bind fun w =>
      match w.1 with
      | 0 => some (none, w.2)
      | 1 => (c.dec w.2).bind fun w' => some (some w'.1, w'.2)
      | _ => none := by
  rw [optional, variants_dec]
  cases tag.dec r with
  | none => rfl
  | some w =>
    obtain ⟨t, r'⟩ := w
    rcases t with _ | _ | t
    · rfl
    · rfl
    · simp [List.find?]

/-! ## Single fields -/

theorem uint_dec (n : Nat) (b : ByteArray) (pos : Nat) :
    (uint n).dec { b, pos } =
      if b.size < pos + n then none else some (loadLE b pos n, { b, pos := pos + n }) := by
  simp only [uint, Rd.take_eq]
  by_cases h : b.size < pos + n
  · simp [h]
  · simp only [h, ite_false, Option.map_some]
    rw [loadLE_extract _ _ _ _ _ (by simp only [ByteArray.size_extract]; omega), Nat.add_zero]

theorem uint_reads {n v : Nat} (h : v < 256 ^ n) : (uint n).Reads v := by
  intro b pos hb
  have he : (uint n).enc v = Bytes.le n v := rfl
  rw [he] at hb ⊢
  have fits := hb.fits
  rw [Bytes.le_size] at fits ⊢
  rw [uint_dec]
  simp only [show ¬ b.size < pos + n by omega, ite_false]
  have read := hb.loadLE_eq 0 n (by rw [Bytes.le_size]; omega)
  rw [Nat.add_zero] at read
  rw [read, Bytes.le, loadLE_storeLE_self _ 0 v n (by simp [Bytes.zeros, Bytes.size_mk]) h]

theorem key_dec (b : ByteArray) (pos : Nat) :
    key.dec { b, pos } =
      if b.size < pos + 32 then none
      else (Pubkey.ofBytes? (b.extract pos (pos + 32))).map fun k => (k, { b, pos := pos + 32 }) := by
  show Rd.key _ = _
  unfold Rd.key
  rw [Rd.take_eq]
  by_cases h : b.size < pos + 32
  · simp [h]
  · simp only [h, ite_false, Option.bind_eq_bind, Option.bind_some]
    cases Pubkey.ofBytes? (b.extract pos (pos + 32)) <;> rfl

theorem key_reads (k : Pubkey) : key.Reads k := by
  intro b pos hb
  have he : key.enc k = k.bytes := rfl
  rw [he] at hb ⊢
  show Rd.key _ = _
  unfold Rd.key
  rw [Rd.take_bytesAt hb k.size_eq, k.size_eq]
  simp only [Option.bind_eq_bind, Option.bind_some, Pubkey.ofBytes?_bytes]
  rfl

theorem bytes_reads {n : Nat} {x : ByteArray} (h : x.size = n) : (bytes n).Reads x := by
  intro b pos hb
  show Rd.take _ n = some (x, { b, pos := pos + x.size })
  rw [Rd.take_bytesAt hb h, h]
  rfl

theorem bool_reads (v : Bool) : bool.Reads v := by
  intro b pos hb
  show Rd.flag _ = some (v, { b, pos := pos + 1 })
  unfold Rd.flag Rd.u8
  rw [Rd.take_bytesAt (n := 1) hb (by cases v <;> rfl)]
  cases v <;> rfl

theorem unit_reads (v : Unit) : unit.Reads v := by
  intro b pos _
  rfl

theorem prod_reads {a : Codec α} {b : Codec β} {x : α} {y : β} (ha : a.Reads x) (hb : b.Reads y) :
    (prod a b).Reads (x, y) := by
  intro buf pos h
  have he : (prod a b).enc (x, y) = a.enc x ++ b.enc y := rfl
  rw [he] at h ⊢
  obtain ⟨h1, h2⟩ := h.split
  simp only [prod, ha buf pos h1, hb buf _ h2, Option.bind_eq_bind, Option.bind_some,
    ByteArray.size_append, Nat.add_assoc]
  rfl

theorem filter_reads {c : Codec α} {p : α → Bool} {v : α} (h : c.Reads v) (hp : p v = true) :
    (c.filter p).Reads v := by
  intro b pos hb
  simp only [filter, h b pos hb, Option.bind_eq_bind, Option.bind_some, hp, ite_true]
  rfl

/-! ## Enums -/

/-- The variant at index `i` of an enum reads back the values it recognises,
if it is the first variant to recognise them and the first with its tag. -/
theorem variants_reads {tag : Codec Nat} {vs : List (Variant α)} {v : α} (i : Nat) (hi : i < vs.length)
    {x : vs[i].β} (henc : (variants tag vs).enc v = tag.enc vs[i].tag ++ vs[i].payload.enc x)
    (hfind : vs.find? (·.tag == vs[i].tag) = some vs[i]) (hbuild : vs[i].build x = v)
    (htag : tag.Reads vs[i].tag) (hx : vs[i].payload.Reads x) : (variants tag vs).Reads v := by
  intro b pos h
  rw [henc] at h ⊢
  obtain ⟨h1, h2⟩ := h.split
  simp only [variants, htag b pos h1, Option.bind_eq_bind, Option.bind_some, hfind, hx b _ h2,
    hbuild, ByteArray.size_append, Nat.add_assoc]
  rfl

theorem optional_reads {tag : Codec Nat} {c : Codec α} {v : Option α} (htag : ∀ t ≤ 1, tag.Reads t)
    (hc : ∀ x, v = some x → c.Reads x) : (optional tag c).Reads v := by
  cases v with
  | none => exact variants_reads 0 (by simp) (x := ()) rfl rfl rfl (htag 0 (by omega)) (unit_reads ())
  | some x => exact variants_reads 1 (by simp) (x := x) rfl rfl rfl (htag 1 (by omega)) (hc x rfl)

theorem option_reads {c : Codec α} {v : Option α} (hc : ∀ x, v = some x → c.Reads x) :
    (option c).Reads v :=
  optional_reads (fun _ ht => uint_reads (by simp only [Nat.pow_one]; omega)) hc

/-- What `option` reads from arbitrary bytes. -/
theorem option_dec (c : Codec α) (b : ByteArray) (pos : Nat) :
    (option c).dec { b, pos } =
      if b.size < pos + 1 then none
      else match (b.get! pos).toNat with
        | 0 => some (none, { b, pos := pos + 1 })
        | 1 => (c.dec { b, pos := pos + 1 }).bind fun w => some (some w.1, w.2)
        | _ => none := by
  rw [option, optional_dec, show u8 = uint 1 from rfl, uint_dec]
  by_cases h : b.size < pos + 1
  · simp [h]
  · simp only [h, ite_false, Option.bind_some, loadLE, Nat.mul_zero, Nat.add_zero]

/-! ## Records -/

namespace Fields

theorem pure_dec (x : a) (r : Rd) : (pure x : Fields s a).dec r = some (x, r) := rfl

theorem bind_dec (p : Fields s a) (f : a → Fields s β) (r : Rd) :
    (p >>= f).dec r = (p.dec r).bind fun w => (f w.1).dec w.2 := rfl

theorem field_dec (get : s → a) (c : Codec a) : (field get c).dec = c.dec := rfl

/-- `p` reads back, from wherever its bytes for `v` are, the value it
produced along with them. -/
def Reads (p : Fields s a) (v : s) : Prop :=
  ∀ (b : ByteArray) (pos : Nat), BytesAt b pos (p.enc v).1 →
    p.dec { b, pos } = some ((p.enc v).2, { b, pos := pos + (p.enc v).1.size })

theorem pure_reads (x : a) (v : s) : (pure x : Fields s a).Reads v := by
  intro b pos _
  rfl

theorem bind_reads {p : Fields s a} {f : a → Fields s β} {v : s} (hp : p.Reads v)
    (hf : (f (p.enc v).2).Reads v) : (p >>= f).Reads v := by
  intro b pos h
  have h' : BytesAt b pos ((p.enc v).1 ++ ((f (p.enc v).2).enc v).1) := h
  obtain ⟨h1, h2⟩ := h'.split
  show ((p.dec { b, pos }).bind fun w => (f w.1).dec w.2) =
    some (((f (p.enc v).2).enc v).2, { b, pos := pos + ((p.enc v).1 ++ ((f (p.enc v).2).enc v).1).size })
  rw [hp b pos h1, Option.bind_some, hf b _ h2, ByteArray.size_append, Nat.add_assoc]

theorem field_reads {get : s → a} {c : Codec a} {v : s} (h : c.Reads (get v)) : (field get c).Reads v :=
  fun b pos hb => h b pos hb

end Fields

theorem record_dec (p : Fields s s) : (record p).dec = p.dec := rfl

theorem record_reads {p : Fields s s} {v : s} (hp : p.Reads v) (hv : (p.enc v).2 = v) : (record p).Reads v := by
  intro b pos h
  have read := hp b pos h
  rw [hv] at read
  exact read

end Codec
end Bincode
end Svm
