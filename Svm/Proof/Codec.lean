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

private theorem equal_word_bytes (a b : ByteArray) (i j n : Nat)
    (h : loadLE a i n = loadLE b j n) (k : Nat) (hk : k < n) :
    a.get! (i+k) = b.get! (j+k) := by
  induction n generalizing i j k with
  | zero => omega
  | succ n ih =>
    simp only [loadLE] at h
    have := (a.get! i).toNat_lt
    have := (b.get! j).toNat_lt
    cases k with
    | zero => simp only [Nat.add_zero]; apply UInt8.toNat_inj.mp; omega
    | succ k => simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (i+1) (j+1) (by omega) k (by omega)

/-- Reading a whole little-endian field and writing it back preserves every byte. -/
theorem Bytes.le_loadLE (d : ByteArray) (off n : Nat) (h : off + n ≤ d.size) :
    Bytes.le n (loadLE d off n) = d.extract off (off + n) := by
  let bytes := Bytes.le n (loadLE d off n)
  have left : bytes.size = n := by
    unfold bytes Bytes.le
    rw [storeLE_size]
    apply Array.size_replicate
  have right : (d.extract off (off+n)).size = n := by simp [ByteArray.size_extract, Nat.min_eq_left h]
  have word : loadLE bytes 0 n = loadLE d off n :=
    loadLE_storeLE_self _ _ _ _ (by simp [Bytes.zeros, ByteArray.size]) (loadLE_lt ..)
  apply bytes_eq_of_loadLE (left.trans right.symm)
  intro i hi
  change i < bytes.size at hi
  simp only [loadLE, Nat.mul_zero, Nat.add_zero]
  rw [getByte_extract d off (off+n) i (by omega)]
  simpa only [Nat.zero_add] using congrArg UInt8.toNat (equal_word_bytes bytes d 0 off n word i (by omega))

/-- Adjacent ranges of the data, joined. -/
theorem ByteArray.extract_adjacent {a : ByteArray} {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) :
    a.extract i j ++ a.extract j k = a.extract i k := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left hij, Nat.max_eq_right hjk]

/-- One byte of the data is the extract of length one there. -/
theorem ByteArray.mk_get!_eq_extract (d : ByteArray) (i : Nat) (h : i < d.size) : ByteArray.mk #[d.get! i] = d.extract i (i + 1) := by
  rw [ByteArray.extract_add_one (by omega)]
  have : d.get! i = d[i] := by
    change d.data[i]! = d.data[i]'h
    exact getElem!_pos ..
  rw [this]; rfl

namespace Bincode

@[simp] theorem Read.bind_apply (x : Read α) (f : α → Read β) (r : Rd) :
    (x >>= f) r = (x r).bind fun w => f w.1 w.2 := rfl

@[simp] theorem Read.pure_apply (x : α) (r : Rd) :
    (pure x : Read α) r = some (x, r) := rfl

@[simp] theorem Read.map_apply (f : α → β) (x : Read α) (r : Rd) :
    (f <$> x) r = (x r).bind fun w => some (f w.1, w.2) := rfl

@[simp] theorem Read.failure_apply (r : Rd) :
    (failure : Read α) r = none := rfl

@[simp] theorem Read.lift_apply (o : Option α) (r : Rd) :
    (StateT.lift o : Read α) r = o.bind fun x => some (x, r) := rfl

@[simp] theorem Read.guard_apply (p : Prop) [Decidable p] (r : Rd) :
    (guard p : Read Unit) r = if p then some ((), r) else none := by
  unfold guard; split <;> rfl

namespace Rd

theorem take_eq (b : ByteArray) (pos n : Nat) :
    Rd.take { b, pos } n =
      if b.size < pos + n then none else some (b.extract pos (pos + n), { b, pos := pos + n }) := rfl

theorem uint_eq (b : ByteArray) (pos n : Nat) :
    Rd.uint { b, pos } n =
      if b.size < pos + n then none else some (loadLE b pos n, { b, pos := pos + n }) := rfl

/-- Reading an integer in place gives what reading a copy of its bytes gives,
which is how the readers were first written. -/
theorem uint_eq_take (r : Rd) (n : Nat) : r.uint n = (r.take n).map fun w => (loadLE w.1 0 n, w.2) := by
  obtain ⟨b, pos⟩ := r
  rw [uint_eq, take_eq]
  by_cases h : b.size < pos + n
  · simp [h]
  · simp only [h, ite_false, Option.map_some]
    rw [loadLE_extract _ _ _ _ _ (by simp only [ByteArray.size_extract]; omega), Nat.add_zero]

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
    (c.filter p).dec r = (c.dec r).bind fun w => if p w.1 then some w else none := by
  cases h : c.dec r <;> simp [filter, h]; split <;> rfl

theorem tag_dec (c : Codec Nat) (n : Nat) (r : Rd) :
    (tag c n).dec r = (c.dec r).bind fun w => if w.1 == n then some ((), w.2) else none := by
  cases h : c.dec r <;> simp [tag, map, filter, h]; split <;> rfl

theorem variants_dec (tag : Codec Nat) (vs : List (Variant α)) (r : Rd) :
    (variants tag vs).dec r = (tag.dec r).bind fun w =>
      match vs.find? (·.tag == w.1) with
      | none => none
      | some c => (c.payload.dec w.2).bind fun w' => some (c.build w'.1, w'.2) := by
  cases h : tag.dec r with
  | none => simp [variants, h]
  | some w =>
    simp only [variants, Read.bind_apply, h, Option.bind_some]
    cases vs.find? (·.tag == w.1) <;> rfl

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
      if b.size < pos + n then none else some (loadLE b pos n, { b, pos := pos + n }) := rfl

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
  rw [Read.bind_apply, Rd.take_eq]
  by_cases h : b.size < pos + 32
  · simp [h]
  · simp only [h, ite_false, Option.bind_some, Read.lift_apply]
    cases Pubkey.ofBytes? (b.extract pos (pos + 32)) <;> rfl

theorem key_reads (k : Pubkey) : key.Reads k := by
  intro b pos hb
  have he : key.enc k = k.bytes := rfl
  rw [he] at hb ⊢
  show Rd.key _ = _
  unfold Rd.key
  simp [Rd.take_bytesAt hb k.size_eq, k.size_eq, Pubkey.ofBytes?_bytes]

theorem bytes_reads {n : Nat} {x : ByteArray} (h : x.size = n) : (bytes n).Reads x := by
  intro b pos hb
  show Rd.take _ n = some (x, { b, pos := pos + x.size })
  rw [Rd.take_bytesAt hb h, h]
  rfl

theorem bool_reads (v : Bool) : bool.Reads v := by
  intro b pos hb
  show Rd.flag _ = some (v, { b, pos := pos + 1 })
  unfold Rd.flag Rd.u8
  rw [Read.bind_apply, Rd.uint_eq_take, Rd.take_bytesAt (n := 1) hb (by cases v <;> rfl)]
  cases v <;> rfl

theorem bool_dec (b : ByteArray) (pos : Nat) : bool.dec { b, pos } =
    if b.size < pos + 1 then none else if (b.get! pos).toNat > 1 then none
    else some ((b.get! pos).toNat == 1, { b, pos := pos + 1 }) := by
  show Rd.flag _ = _
  unfold Rd.flag
  rw [Read.bind_apply, show Rd.u8 { b, pos } = (uint 1).dec { b, pos } from rfl, uint_dec]
  by_cases h : b.size < pos + 1
  · simp [h]
  · simp only [h, ite_false, Option.bind_some, loadLE, Nat.mul_zero, Nat.add_zero]
    by_cases h2 : (b.get! pos).toNat > 1 <;> simp [h2]

theorem _root_.UInt8.toNat_beq_one (x : UInt8) : (x.toNat == 1) = (x == 1) := by
  by_cases h : x = 1
  · simp [h]
  · have : x.toNat ≠ 1 := fun e => h (UInt8.toNat_inj.mp (by simp [e]))
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

theorem _root_.Option.ite_none_bind (c : Prop) [Decidable c] (o : Option α) (f : α → Option β) :
    (if c then none else o).bind f = if c then none else o.bind f := by
  split <;> rfl

theorem _root_.Option.ite_bind (c : Prop) [Decidable c] (a b : Option α) (f : α → Option β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  split <;> rfl

theorem _root_.Option.ite_none_map (c : Prop) [Decidable c] (o : Option α) (f : α → β) :
    (if c then none else o).map f = if c then none else o.map f := by
  split <;> rfl

theorem unit_reads (v : Unit) : unit.Reads v := by
  intro b pos _
  rfl

theorem prod_reads {a : Codec α} {b : Codec β} {x : α} {y : β} (ha : a.Reads x) (hb : b.Reads y) :
    (prod a b).Reads (x, y) := by
  intro buf pos h
  have he : (prod a b).enc (x, y) = a.enc x ++ b.enc y := rfl
  rw [he] at h ⊢
  obtain ⟨h1, h2⟩ := h.split
  rw [prod_dec, ha buf pos h1, Option.bind_some, hb buf _ h2]
  simp [ByteArray.size_append, Nat.add_assoc]

theorem filter_reads {c : Codec α} {p : α → Bool} {v : α} (h : c.Reads v) (hp : p v = true) :
    (c.filter p).Reads v := by
  intro b pos hb
  have he : (c.filter p).enc v = c.enc v := rfl
  rw [he] at hb ⊢
  rw [filter_dec, h b pos hb]
  simp [hp]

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
  rw [variants_dec]
  simp only [htag b pos h1, Option.bind_some, hfind, hx b _ h2, hbuild, ByteArray.size_append, Nat.add_assoc]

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

/-! ## More single fields -/

/-- Reading a byte in place gives what reading a copy of it gives. -/
theorem byte_dec_take (r : Rd) : byte.dec r = (r.take 1).map fun w => (w.1.get! 0, w.2) := by
  obtain ⟨b, pos⟩ := r
  show (if b.size < pos + 1 then none else some (b.get! pos, _)) = _
  rw [Rd.take_eq]
  by_cases h : b.size < pos + 1
  · simp [h]
  · simp only [h, ite_false, Option.map_some,
      getByte_extract b pos (pos + 1) 0 (by simp only [ByteArray.size_extract]; omega), Nat.add_zero]

/-- Moving past `n` bytes ends where taking them does. -/
theorem skip_dec_take (n : Nat) (r : Rd) : (skip n).dec r = (r.take n).map fun w => ((), w.2) := by
  obtain ⟨b, pos⟩ := r
  show (if b.size < pos + n then none else some ((), _)) = _
  rw [Rd.take_eq]
  split <;> rfl

theorem byte_reads (x : UInt8) : byte.Reads x := by
  intro b pos hb
  rw [byte_dec_take, Rd.take_bytesAt (n := 1) hb rfl]
  rfl

theorem skip_reads (n : Nat) : (skip n).Reads () := by
  intro b pos hb
  have hs : (skip n).enc () = Bytes.zeros n := rfl
  have hz : (Bytes.zeros n).size = n := by simp [Bytes.zeros, Bytes.size_mk]
  rw [hs] at hb ⊢
  rw [skip_dec_take, Rd.take_bytesAt hb hz, hz]
  rfl

theorem map_reads {c : Codec α} {f : α → β} {g : β → α} {y : β} (hc : c.Reads (g y)) (hfg : f (g y) = y) :
    (c.map f g).Reads y := by
  intro b pos hb
  have he : (c.map f g).enc y = c.enc (g y) := rfl
  rw [he] at hb ⊢
  simp [map, hc b pos hb, hfg]

theorem i64_reads (x : Int64) : i64.Reads x :=
  map_reads (uint_reads (UInt64.toNat_lt _)) (by simp)

/-! ## Sequences -/

theorem many_enc_push (n : Nat) (c : Codec α) (xs : Array α) (x : α) :
    (many n c).enc (xs.push x) = (many n c).enc xs ++ c.enc x := by
  simp [many]

theorem many_reads {c : Codec α} {xs : Array α} (h : ∀ x ∈ xs, c.Reads x) : (many xs.size c).Reads xs := by
  suffices ∀ k, k ≤ xs.size → (many k c).Reads (xs.extract 0 k) by
    simpa [Array.extract_size] using this xs.size (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro _ b pos _
    simp [many, Rd.many]
  | succ k ih =>
    intro hk
    have hlt : k < xs.size := by omega
    rw [Array.extract_succ_right (by omega) hlt]
    intro b pos hb
    have he : (many (k + 1) c).enc ((xs.extract 0 k).push xs[k]) =
        (many k c).enc (xs.extract 0 k) ++ c.enc xs[k] := by
      rw [many_enc_push]; rfl
    rw [he] at hb ⊢
    obtain ⟨h1, h2⟩ := hb.split
    show Rd.many c.dec (k + 1) _ = _
    simp only [Rd.many, Read.bind_apply, Read.pure_apply]
    rw [show Rd.many c.dec k { b, pos } = (many k c).dec { b, pos } from rfl, ih (by omega) b pos h1,
      Option.bind_some]
    simp only
    rw [h xs[k] (Array.getElem_mem hlt) b _ h2]
    simp [ByteArray.size_append, Nat.add_assoc]

theorem vec_reads {max : Nat} {c : Codec α} {xs : Array α} (hmax : xs.size ≤ max) (hfit : xs.size < 2 ^ 64)
    (h : ∀ x ∈ xs, c.Reads x) : (vec max c).Reads xs := by
  intro b pos hb
  have he : (vec max c).enc xs = (uint 8).enc xs.size ++ (many xs.size c).enc xs := rfl
  rw [he] at hb ⊢
  obtain ⟨h1, h2⟩ := hb.split
  show Rd.vec max c.dec _ = _
  unfold Rd.vec
  rw [Read.bind_apply, show Rd.u64 { b, pos } = (uint 8).dec { b, pos } from rfl,
    uint_reads (by simpa using hfit) b pos h1]
  simp only [Option.bind_some, show ¬ xs.size > max by omega, ite_false]
  rw [show Rd.many c.dec xs.size _ = (many xs.size c).dec _ from rfl, many_reads h b _ h2]
  simp [ByteArray.size_append, Nat.add_assoc]

theorem sized_reads {len : Codec Nat} {unit : Nat} {x : ByteArray} (hdiv : x.size % unit = 0)
    (hlen : len.Reads (x.size / unit)) : (sized len unit).Reads x := by
  intro b pos hb
  have he : (sized len unit).enc x = len.enc (x.size / unit) ++ x := rfl
  have hm : x.size / unit * unit = x.size := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
  rw [he] at hb ⊢
  obtain ⟨h1, h2⟩ := hb.split
  show (len.dec _).bind _ = _
  rw [hlen b pos h1, Option.bind_some]
  simp only
  rw [Rd.take_bytesAt h2 hm.symm]
  simp [hm, ByteArray.size_append, Nat.add_assoc]

theorem str_reads {s : ByteArray} (hfit : s.size < 2 ^ 64) (hutf : s.size = 0 ∨ s.validateUTF8 = true) :
    str.Reads s := by
  intro b pos hb
  have he : str.enc s = (uint 8).enc s.size ++ s := rfl
  rw [he] at hb ⊢
  obtain ⟨h1, h2⟩ := hb.split
  show Rd.str _ = _
  unfold Rd.str
  rw [Read.bind_apply, show Rd.u64 { b, pos } = (uint 8).dec { b, pos } from rfl,
    uint_reads (by simpa using hfit) b pos h1]
  simp only [Option.bind_some, Read.bind_apply]
  rw [Rd.take_bytesAt h2 rfl]
  simp only [Option.bind_some]
  rcases hutf with h0 | hv
  · simp [h0, ByteArray.size_append]
  · simp [hv, ByteArray.size_append, Nat.add_assoc]

/-! ## Fixed-width pieces

A piece is fixed when, from any position in the buffer, it reads `w` bytes
and its value is a function of the buffer and the position.  Fixed pieces
combine into fixed records, whose decoders then have a closed form. -/

def Fixed (c : Codec α) (w : Nat) (read : ByteArray → Nat → α) : Prop :=
  ∀ b pos, pos ≤ b.size →
    c.dec { b, pos } = if b.size < pos + w then none else some (read b pos, { b, pos := pos + w })

theorem uint_fixed (n : Nat) : (uint n).Fixed n fun b pos => loadLE b pos n := fun b pos _ => uint_dec n b pos

/-- The key at `pos`, or the zero key past the end. -/
def keyAt (b : ByteArray) (pos : Nat) : Pubkey := (Pubkey.ofBytes? (b.extract pos (pos + 32))).getD default

theorem key_fixed : key.Fixed 32 keyAt := by
  intro b pos _
  rw [key_dec]
  by_cases h : b.size < pos + 32
  · simp [h]
  · have hs : (b.extract pos (pos + 32)).size = 32 := by simp only [ByteArray.size_extract]; omega
    simp [h, keyAt, Pubkey.ofBytes?, hs]

theorem bytes_fixed (n : Nat) : (bytes n).Fixed n fun b pos => b.extract pos (pos + n) :=
  fun b pos _ => Rd.take_eq b pos n

theorem byte_fixed : byte.Fixed 1 fun b pos => b.get! pos := fun _ _ _ => rfl

theorem skip_fixed (n : Nat) : (skip n).Fixed n fun _ _ => () := fun _ _ _ => rfl

theorem skip_dec (n : Nat) (b : ByteArray) (pos : Nat) :
    (skip n).dec { b, pos } = if b.size < pos + n then none else some ((), { b, pos := pos + n }) := rfl

/-- A key read never fails on bytes that are there. -/
theorem key_dec_at (b : ByteArray) (pos : Nat) :
    key.dec { b, pos } = if b.size < pos + 32 then none else some (keyAt b pos, { b, pos := pos + 32 }) := by
  by_cases h : pos ≤ b.size
  · exact key_fixed b pos h
  · rw [key_dec]; simp [show b.size < pos + 32 by omega]

theorem map_fixed {c : Codec α} {f : α → β} {g : β → α} {w : Nat} {read : ByteArray → Nat → α}
    (h : c.Fixed w read) : (c.map f g).Fixed w fun b pos => f (read b pos) := by
  intro b pos hp
  simp only [map, Read.map_apply, h b pos hp]
  split <;> rfl

theorem prod_fixed {a : Codec α} {c : Codec β} {wa wc : Nat} {ra : ByteArray → Nat → α} {rc : ByteArray → Nat → β}
    (ha : a.Fixed wa ra) (hc : c.Fixed wc rc) :
    (prod a c).Fixed (wa + wc) fun b pos => (ra b pos, rc b (pos + wa)) := by
  intro b pos hp
  rw [prod_dec, ha b pos hp]
  by_cases h1 : b.size < pos + wa
  · simp [h1, show b.size < pos + (wa + wc) by omega]
  · simp only [h1, ite_false, Option.bind_some]
    rw [hc b (pos + wa) (by omega)]
    by_cases h2 : b.size < pos + wa + wc
    · simp [h2, show b.size < pos + (wa + wc) by omega]
    · simp [show ¬ b.size < pos + (wa + wc) by omega, Nat.add_assoc]

theorem many_fixed {c : Codec α} {w : Nat} {read : ByteArray → Nat → α} (h : c.Fixed w read) (n : Nat) :
    (many n c).Fixed (n * w) fun b pos => (Array.range n).map fun i => read b (pos + w * i) := by
  induction n with
  | zero => intro b pos hp; simp [many, Rd.many, Nat.not_lt.mpr hp]
  | succ n ih =>
    intro b pos hp
    show Rd.many c.dec (n + 1) _ = _
    simp only [Rd.many, Read.bind_apply, Read.pure_apply]
    rw [show Rd.many c.dec n { b, pos } = (many n c).dec { b, pos } from rfl, ih b pos hp]
    have hs : (n + 1) * w = n * w + w := Nat.succ_mul n w
    by_cases h1 : b.size < pos + n * w
    · have : b.size < pos + (n + 1) * w := by rw [hs]; omega
      simp [h1, this]
    · simp only [h1, ite_false, Option.bind_some]
      rw [h b (pos + n * w) (by omega)]
      by_cases h2 : b.size < pos + n * w + w
      · have : b.size < pos + (n + 1) * w := by rw [hs]; omega
        simp only [h2, ite_true, Option.bind_none, this]
      · have : ¬ b.size < pos + (n + 1) * w := by rw [hs]; omega
        simp only [h2, ite_false, Option.bind_some, this]
        change some _ = some _
        congr 1
        refine Prod.ext ?_ ?_
        · show (Array.map _ (Array.range n)).push _ = Array.map _ (Array.range (n + 1))
          rw [Array.range_succ, Array.map_append, Array.push_eq_append, Nat.mul_comm n w]
          simp
        · show ({ b, pos := pos + n * w + w } : Rd) = { b, pos := pos + (n + 1) * w }
          rw [hs, Nat.add_assoc]

/-- A `vec` of fixed-width values: the length, then that many values in place. -/
theorem vec_fixed_dec {max w : Nat} {c : Codec α} {read : ByteArray → Nat → α} (h : c.Fixed w read)
    (b : ByteArray) (pos : Nat) :
    (vec max c).dec { b, pos } =
      if b.size < pos + 8 then none
      else if loadLE b pos 8 > max then none
      else if b.size < pos + 8 + loadLE b pos 8 * w then none
      else some ((Array.range (loadLE b pos 8)).map (fun i => read b (pos + 8 + w * i)),
        { b, pos := pos + 8 + loadLE b pos 8 * w }) := by
  show Rd.vec max c.dec _ = _
  unfold Rd.vec
  rw [Read.bind_apply, show Rd.u64 { b, pos } = (uint 8).dec { b, pos } from rfl, uint_dec]
  generalize loadLE b pos 8 = n
  by_cases h1 : b.size < pos + 8
  · simp [h1]
  · simp only [h1, ite_false, Option.bind_some]
    by_cases h2 : n > max
    · simp [h2]
    · simp only [h2, ite_false]
      exact many_fixed h n b (pos + 8) (by omega)

theorem rest_dec (b : ByteArray) (pos : Nat) : rest.dec { b, pos } = some (b.extract pos b.size, { b, pos := b.size }) :=
  rfl

theorem Fixed.decode_eq {c : Codec α} {w : Nat} {read : ByteArray → Nat → α} (h : c.Fixed w read) (d : ByteArray) :
    c.decode d = if d.size < w then none else some (read d 0) := by
  simp only [decode]
  rw [show ({ b := d } : Rd) = { b := d, pos := 0 } from rfl, h d 0 (Nat.zero_le _), Nat.zero_add]
  split <;> rfl

theorem Fixed.decodeExact_eq {c : Codec α} {w : Nat} {read : ByteArray → Nat → α} (h : c.Fixed w read)
    (d : ByteArray) : c.decodeExact d = if d.size = w then some (read d 0) else none := by
  simp only [decodeExact]
  rw [show ({ b := d } : Rd) = { b := d, pos := 0 } from rfl, h d 0 (Nat.zero_le _), Nat.zero_add]
  by_cases h1 : d.size < w
  · simp [h1, show d.size ≠ w by omega]
  · by_cases h2 : d.size = w
    · simp [h2]
    · simp [h1, h2, Ne.symm h2]

/-! ## Records -/

theorem ByteArray.push_eq_append (b : ByteArray) (x : UInt8) : b.push x = b ++ ⟨#[x]⟩ := by
  apply ByteArray.ext
  simp [ByteArray.data_append, ByteArray.data_push]

/-- Appending to a byte string: the start may be split off a left fold. -/
theorem foldl_append_init (f : α → ByteArray) (xs : Array α) (a : ByteArray) :
    xs.foldl (fun b e => b ++ f e) a = a ++ xs.foldl (fun b e => b ++ f e) ByteArray.empty := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  induction xs.toList generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [ih (a ++ f x), ih (ByteArray.empty ++ f x)]
    simp [ByteArray.append_assoc]

theorem uint_enc (n v : Nat) : (uint n).enc v = Bytes.le n v := rfl
theorem map_dec (f : α → β) (g : β → α) (c : Codec α) (r : Rd) :
    (c.map f g).dec r = (c.dec r).map fun w => (f w.1, w.2) := by
  cases h : c.dec r <;> simp [map, h]
theorem vec_dec (max : Nat) (c : Codec α) : (vec max c).dec = Rd.vec max c.dec := rfl

/-- `Option<u64>`, as the hand-written vote decoders in `Svm.Proof.Lib` wrote it. -/
def _root_.Svm.Bincode.Rd.optU64 : Read (Option Nat) := do
  if !(← Rd.flag) then return none
  some <$> Rd.u64

/-- `option u64` reads what `Rd.optU64` reads. -/
theorem option_u64_dec (r : Rd) : (option u64).dec r = r.optU64 := by
  obtain ⟨b, pos⟩ := r
  rw [option_dec]
  unfold Rd.optU64
  rw [Read.bind_apply, show Rd.flag { b, pos } = bool.dec { b, pos } from rfl, bool_dec]
  by_cases h : b.size < pos + 1
  · simp [h]
  · simp only [h, ite_false]
    rcases (b.get! pos).toNat with _ | _ | t
    · simp
    · simp only [show ¬ (0 + 1 > 1) by omega, ite_false, Option.bind_some,
        show (0 + 1 == 1) = true from rfl, Bool.not_true, Bool.false_eq_true, Read.map_apply]
      rfl
    · simp
theorem map_enc (f : α → β) (g : β → α) (c : Codec α) (y : β) : (c.map f g).enc y = c.enc (g y) := rfl
theorem followedBy_dec (c : Codec α) (s : Codec Unit) (r : Rd) :
    (c.followedBy s).dec r = ((c.prod s).dec r).map fun w => (w.1.1, w.2) :=
  map_dec _ _ _ _
theorem followedBy_enc (c : Codec α) (s : Codec Unit) (x : α) : (c.followedBy s).enc x = c.enc x ++ s.enc () := rfl
theorem byte_enc (x : UInt8) : byte.enc x = ⟨#[x]⟩ := rfl
theorem rest_enc (x : ByteArray) : rest.enc x = x := rfl
theorem str_enc (s : ByteArray) : str.enc s = Bytes.le 8 s.size ++ s := rfl
theorem unit_enc : unit.enc () = ByteArray.empty := rfl
theorem vec_enc (max : Nat) (c : Codec α) (xs : Array α) :
    (vec max c).enc xs = Bytes.le 8 xs.size ++ xs.foldl (fun b x => b ++ c.enc x) ByteArray.empty := rfl


namespace Fields

theorem pure_dec (x : a) (r : Rd) : (pure x : Fields s a).dec r = some (x, r) := rfl

theorem pure_enc (x : a) (v : s) : (pure x : Fields s a).enc v = (ByteArray.empty, x) := rfl

theorem bind_enc (p : Fields s a) (f : a → Fields s β) (v : s) :
    (p >>= f).enc v = ((p.enc v).1 ++ ((f (p.enc v).2).enc v).1, ((f (p.enc v).2).enc v).2) := rfl

theorem field_enc (get : s → a) (c : Codec a) (v : s) : (field get c).enc v = (c.enc (get v), get v) := rfl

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

def Fixed (p : Fields s a) (w : Nat) (read : ByteArray → Nat → a) : Prop :=
  ∀ b pos, pos ≤ b.size →
    p.dec { b, pos } = if b.size < pos + w then none else some (read b pos, { b, pos := pos + w })

theorem pure_fixed (x : a) : (pure x : Fields s a).Fixed 0 fun _ _ => x := by
  intro b pos hp
  simp [pure_dec, Nat.not_lt.mpr hp]

theorem field_fixed {get : s → a} {c : Codec a} {w : Nat} {read : ByteArray → Nat → a} (h : c.Fixed w read) :
    (field get c).Fixed w read := h

theorem bind_fixed {p : Fields s a} {f : a → Fields s β} {w₁ w₂ : Nat} {r₁ : ByteArray → Nat → a}
    {r₂ : a → ByteArray → Nat → β} (hp : p.Fixed w₁ r₁) (hf : ∀ x, (f x).Fixed w₂ (r₂ x)) :
    (p >>= f).Fixed (w₁ + w₂) fun b pos => r₂ (r₁ b pos) b (pos + w₁) := by
  intro b pos hpos
  rw [bind_dec, hp b pos hpos]
  by_cases h1 : b.size < pos + w₁
  · simp [h1, show b.size < pos + (w₁ + w₂) by omega]
  · simp only [h1, ite_false, Option.bind_some]
    rw [hf _ b (pos + w₁) (by omega)]
    by_cases h2 : b.size < pos + w₁ + w₂
    · simp [h2, show b.size < pos + (w₁ + w₂) by omega]
    · simp [show ¬ b.size < pos + (w₁ + w₂) by omega, Nat.add_assoc]

end Fields

theorem record_dec (p : Fields s s) : (record p).dec = p.dec := rfl

theorem record_enc (p : Fields s s) (v : s) : (record p).enc v = (p.enc v).1 := rfl

theorem record_fixed {p : Fields s s} {w : Nat} {read : ByteArray → Nat → s} (h : p.Fixed w read) :
    (record p).Fixed w read := h

theorem record_reads {p : Fields s s} {v : s} (hp : p.Reads v) (hv : (p.enc v).2 = v) : (record p).Reads v := by
  intro b pos h
  have read := hp b pos h
  rw [hv] at read
  exact read

theorem u8_fixed : u8.Fixed 1 fun b pos => loadLE b pos 1 := uint_fixed 1
theorem u16_fixed : u16.Fixed 2 fun b pos => loadLE b pos 2 := uint_fixed 2
theorem u32_fixed : u32.Fixed 4 fun b pos => loadLE b pos 4 := uint_fixed 4
theorem u64_fixed : u64.Fixed 8 fun b pos => loadLE b pos 8 := uint_fixed 8

/-- `Fixed`, with its width and closed form, for a record of fixed pieces.  It
matches the pieces as written, so a codec defined by name is unfolded first. -/
macro "codec_fixed" : tactic => `(tactic| with_reducible repeat' first
  | exact Fields.pure_fixed _
  | exact u8_fixed
  | exact u16_fixed
  | exact u32_fixed
  | exact u64_fixed
  | exact uint_fixed _
  | exact skip_fixed _
  | exact key_fixed
  | apply record_fixed
  | apply Fields.field_fixed
  | apply Fields.bind_fixed
  | intro _)

/-- A fixed piece read with `readAt` at its own width: its closed form, on a
buffer padded with zeros if the piece runs past the end. -/
theorem readAt_fixed [Inhabited α] {c : Codec α} {w : Nat} {read : ByteArray → Nat → α} (h : c.Fixed w read)
    {width : Nat} (hw : w = width) (b : ByteArray) (pos : Nat) :
    c.readAt width b pos = read (if pos + width ≤ b.size then b else b ++ Bytes.zeros (pos + width - b.size)) pos := by
  unfold readAt
  generalize hb : (if pos + width ≤ b.size then b else b ++ Bytes.zeros (pos + width - b.size)) = b'
  have hs : pos + width ≤ b'.size := by
    subst hb
    split
    · assumption
    · have hz : (Bytes.zeros (pos + width - b.size)).size = pos + width - b.size := Array.size_replicate ..
      rw [ByteArray.size_append, hz]
      omega
  simp only [h b' pos (by omega), show ¬ b'.size < pos + w by omega, ite_false]

end Codec
end Bincode
end Svm
