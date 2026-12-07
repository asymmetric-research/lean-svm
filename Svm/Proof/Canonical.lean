import Svm.Proof.Codec

/-!
# Codecs that read only their own encodings

`Codec.Exact c`: whenever `c` reads a value, the bytes it moved over are the
encoding of that value.  Together with `Codec.Reads` (a value reads back from
its encoding) this makes a codec a bijection between values and the byte
strings it accepts.  Each piece is exact; the compact `u16` is exact because
its reader rejects aliases.
-/

namespace Svm.Bincode.Codec
/-- `c` reads only its own encodings: a successful read stays in the same
buffer, moves forward, and passes over exactly the encoding of the value it
returns. -/
def Exact (c : Codec α) : Prop :=
  ∀ (r : Rd) (x : α) (r' : Rd), c.dec r = some (x, r') →
    r'.b = r.b ∧ r.pos ≤ r'.pos ∧ c.enc x = r.b.extract r.pos r'.pos

theorem uint_exact (n : Nat) : (uint n).Exact := by
  intro ⟨b, pos⟩ x r h
  rw [uint_dec] at h
  by_cases hs : b.size < pos + n
  · simp [hs] at h
  · simp only [hs, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, Nat.le_add_right _ _, Bytes.le_loadLE b pos n (by omega)⟩

theorem key_exact : key.Exact := by
  intro ⟨b, pos⟩ k r h
  rw [key_dec] at h
  by_cases hs : b.size < pos + 32
  · simp [hs] at h
  · simp only [hs, ite_false, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨k', hk, rfl, rfl⟩ := h
    refine ⟨rfl, Nat.le_add_right _ _, ?_⟩
    simp only [Pubkey.ofBytes?] at hk
    split at hk
    · cases hk; rfl
    · cases hk

theorem bytes_exact (n : Nat) : (bytes n).Exact := by
  intro ⟨b, pos⟩ x r h
  rw [bytes_dec, Rd.take_eq] at h
  by_cases hs : b.size < pos + n
  · simp [hs] at h
  · simp only [hs, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, Nat.le_add_right _ _, rfl⟩

theorem filter_exact {c : Codec α} (hc : c.Exact) (p : α → Bool) : (c.filter p).Exact := by
  intro r x r' h
  rw [filter_dec, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, hp⟩ := h
  split at hp
  · cases hp; exact hc r x r' hw
  · cases hp

theorem map_exact {c : Codec α} (hc : c.Exact) {f : α → β} {g : β → α} (hgf : ∀ x, g (f x) = x) :
    (c.map f g).Exact := by
  intro r y r' h
  rw [map_dec, Option.map_eq_some_iff] at h
  obtain ⟨⟨x, r''⟩, hw, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨h1, h2, h3⟩ := hc r x r'' hw
  exact ⟨h1, h2, by rw [map_enc, hgf]; exact h3⟩

theorem tag_exact {c : Codec Nat} (hc : c.Exact) (n : Nat) : (tag c n).Exact := by
  intro r u r' h
  rw [tag_dec, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, hp⟩ := h
  split at hp
  · rename_i heq
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    obtain ⟨h1, h2, h3⟩ := hc r w.1 w.2 hw
    refine ⟨h1, h2, ?_⟩
    have : w.1 = n := by simpa using heq
    show c.enc n = _
    rw [← this]; exact h3
  · cases hp

/-- Adjacent ranges of one buffer. -/
theorem join {b : ByteArray} {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) :
    b.extract i j ++ b.extract j k = b.extract i k := ByteArray.extract_adjacent hij hjk

theorem prod_exact {a : Codec α} {c : Codec β} (ha : a.Exact) (hc : c.Exact) : (a.prod c).Exact := by
  intro r ⟨x, y⟩ r' h
  rw [prod_dec, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨w', hw', h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨b1, p1, e1⟩ := ha r w.1 w.2 hw
  obtain ⟨b2, p2, e2⟩ := hc w.2 w'.1 w'.2 hw'
  refine ⟨b2.trans b1, Nat.le_trans p1 p2, ?_⟩
  rw [prod_enc, e1, e2, b1, join p1 p2]

theorem many_size {item : Rd → Option (α × Rd)} : ∀ {n r xs r'}, Rd.many item n r = some (xs, r') → xs.size = n
  | 0, r, xs, r', h => by simp [Rd.many] at h; rw [h.1]; rfl
  | n + 1, r, xs, r', h => by
    simp only [Rd.many, Read.bind_apply, Read.pure_apply, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, w', hw', h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, Array.size_push, many_size hw]

theorem many_exact {c : Codec α} (hc : c.Exact) : ∀ n, (many n c).Exact
  | 0 => by
    intro r xs r' h
    simp only [many, Rd.many, Read.pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [many]
  | n + 1 => by
    intro r xs r' h
    simp only [many, Rd.many, Read.bind_apply, Read.pure_apply, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, w', hw', h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, p1, e1⟩ := many_exact hc n r w.1 w.2 hw
    obtain ⟨b2, p2, e2⟩ := hc w.2 w'.1 w'.2 hw'
    refine ⟨b2.trans b1, Nat.le_trans p1 p2, ?_⟩
    rw [many_enc_push, show (many (n + 1) c).enc w.1 = (many n c).enc w.1 from rfl, e1, e2, b1, join p1 p2]

theorem le_one_mod (x : Nat) : Bytes.le 1 x = Bytes.le 1 (x % 256) := by
  simp [Bytes.le, storeLE]

set_option maxRecDepth 100000 in
private theorem or128_small : ∀ y < 256, y ||| 128 = y % 128 + 128 := by decide

/-- Setting the top bit of a byte. -/
theorem or128 (x : Nat) : (x ||| 128) % 256 = x % 128 + 128 := by
  have h := Nat.or_mod_two_pow (a := x) (b := 128) (n := 8)
  rw [show (2 : Nat) ^ 8 = 256 from rfl, show (128 : Nat) % 256 = 128 from rfl] at h
  rw [h, or128_small (x % 256) (Nat.mod_lt _ (by decide))]
  omega

theorem u8_lt {r r' : Rd} {a : Nat} (h : Rd.u8 r = some (a, r')) : a < 256 := by
  obtain ⟨b, pos⟩ := r
  simp only [Rd.u8, Rd.uint_eq] at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact loadLE_lt b pos 1

/-- The byte with the top bit set, written back. -/
private theorem le_or128 {x a : Nat} (hx : x % 128 = a % 128) (ha : 128 ≤ a) (ha' : a < 256) :
    Bytes.le 1 (x ||| 128) = Bytes.le 1 a := by
  rw [le_one_mod, or128, le_one_mod a]
  congr 1
  omega

private theorem ite_some_bind' (c : Prop) [Decidable c] (x : α) (f : α → Option β) :
    (if c then some x else none).bind f = if c then f x else none := by
  by_cases h : c <;> simp [h]

theorem compactU16_exact : compactU16.Exact := by
  intro r x r' h
  have hu := uint_exact 1
  simp only [compactU16] at h ⊢
  unfold Rd.compactU16 at h
  rw [Read.bind_apply, Option.bind_eq_some_iff] at h
  obtain ⟨wa, ha, h⟩ := h
  have la := u8_lt ha
  obtain ⟨ba, pa, ea⟩ := hu r wa.1 wa.2 ha
  change Bytes.le 1 wa.1 = _ at ea
  by_cases h1 : wa.1 < 128
  · simp only [h1, ite_true, Read.pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [h1, ite_true]
    exact ⟨ba, pa, ea⟩
  · simp only [h1, ite_false] at h
    rw [Read.bind_apply, Option.bind_eq_some_iff] at h
    obtain ⟨wb, hb, h⟩ := h
    have lb := u8_lt hb
    obtain ⟨bb, pb, eb⟩ := hu wa.2 wb.1 wb.2 hb
    change Bytes.le 1 wb.1 = _ at eb
    rw [Read.bind_apply, Read.guard_apply] at h
    by_cases h0 : wb.1 = 0
    · simp [h0] at h
    simp only [h0, ne_eq, not_false_eq_true, ite_true, Option.bind_some] at h
    by_cases h2 : wb.1 < 128
    · simp only [h2, ite_true, Read.pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [show ¬ wa.1 % 128 + 128 * wb.1 < 128 by omega, show wa.1 % 128 + 128 * wb.1 < 16384 by omega,
        ite_false, ite_true, Nat.shiftRight_eq_div_pow]
      rw [le_or128 (a := wa.1) (by omega) (by omega) la, show (wa.1 % 128 + 128 * wb.1) / 2 ^ 7 = wb.1 by omega,
        ea, eb, ba, join pa pb]
      exact ⟨bb.trans ba, Nat.le_trans pa pb, rfl⟩
    · simp only [h2, ite_false] at h
      rw [Read.bind_apply, Option.bind_eq_some_iff] at h
      obtain ⟨wc, hc, h⟩ := h
      obtain ⟨bc, pc, ec⟩ := hu wb.2 wc.1 wc.2 hc
      change Bytes.le 1 wc.1 = _ at ec
      rw [Read.bind_apply, Read.guard_apply] at h
      by_cases h3 : 0 < wc.1 ∧ wc.1 ≤ 3
      · simp [h3] at h
        obtain ⟨rfl, rfl⟩ := h
        have big : ¬ wa.1 % 128 + 128 * (wb.1 % 128) + 16384 * wc.1 < 16384 := by omega
        simp only [show ¬ wa.1 % 128 + 128 * (wb.1 % 128) + 16384 * wc.1 < 128 by omega, big, ite_false,
          Nat.shiftRight_eq_div_pow]
        rw [le_or128 (a := wa.1) (by omega) (by omega) la,
          le_or128 (a := wb.1) (by omega) (by omega) lb,
          show (wa.1 % 128 + 128 * (wb.1 % 128) + 16384 * wc.1) / 2 ^ 14 = wc.1 by omega,
          ea, eb, ec, bb, ba, join pa pb, join (Nat.le_trans pa pb) pc]
        exact ⟨bc.trans (bb.trans ba), Nat.le_trans (Nat.le_trans pa pb) pc, rfl⟩
      · simp [h3] at h

theorem shortVec_exact {c : Codec α} (hc : c.Exact) (max : Nat) : (shortVec max c).Exact := by
  intro r xs r' h
  simp only [shortVec, Read.bind_apply, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, h⟩ := h
  split at h
  · cases h
  · obtain ⟨b1, p1, e1⟩ := compactU16_exact r w.1 w.2 hw
    obtain ⟨b2, p2, e2⟩ := many_exact hc w.1 w.2 xs r' h
    have hs := many_size h
    refine ⟨b2.trans b1, Nat.le_trans p1 p2, ?_⟩
    show compactU16.enc xs.size ++ (many xs.size c).enc xs = _
    rw [hs, e1, e2, b1, join p1 p2]

theorem take_size {r r' : Rd} {n : Nat} {x : ByteArray} (h : r.take n = some (x, r')) : x.size = n := by
  obtain ⟨b, pos⟩ := r
  rw [Rd.take_eq] at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ByteArray.size_extract]; omega

theorem sized_exact {len : Codec Nat} (hl : len.Exact) : (sized len 1).Exact := by
  intro r x r' h
  simp only [sized, Read.bind_apply, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨b1, p1, e1⟩ := hl r w.1 w.2 hw
  obtain ⟨b2, p2, e2⟩ := bytes_exact (w.1 * 1) w.2 x r' h
  have hx := take_size h
  refine ⟨b2.trans b1, Nat.le_trans p1 p2, ?_⟩
  show len.enc (x.size / 1) ++ x = _
  rw [Nat.div_one, hx, Nat.mul_one, e1]
  change x = _ at e2
  rw [e2, b1, join p1 p2]

theorem const_exact (x : α) : (const x).Exact := by
  intro r y r' h
  simp only [const, Read.pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, Nat.le_refl _, by simp [const]⟩

theorem when_exact {c : Codec α} (hc : c.Exact) (present : Bool) : (when present c).Exact := by
  intro r o r' h
  simp only [when] at h
  split at h
  · simp only [Read.map_apply, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨x, r''⟩, hw, rfl, rfl⟩ := h
    exact hc r x r'' hw
  · simp only [Read.pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, Nat.le_refl _, by simp [when]⟩

theorem ite_exact {c : Prop} [Decidable c] {a b : Codec α} (ha : a.Exact) (hb : b.Exact) :
    (if c then a else b).Exact := by
  split
  · exact ha
  · exact hb

theorem list_foldl_append (f : α → ByteArray) (xs : List α) (a : ByteArray) :
    xs.foldl (fun b e => b ++ f e) a = a ++ xs.foldl (fun b e => b ++ f e) ByteArray.empty := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, ih (ByteArray.empty ++ f x)]; simp [ByteArray.append_assoc]

theorem when_isSome {b : Bool} {c : Codec α} {r : Rd} {o : Option α} {r' : Rd}
    (h : (when b c).dec r = some (o, r')) : o.isSome = b := by
  simp only [when] at h
  split at h
  · rename_i hb
    simp only [Read.map_apply, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨w, -, rfl, rfl⟩ := h
    rw [hb]; rfl
  · rename_i hb
    simp only [Read.pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simpa using hb

theorem filter_value {c : Codec α} {p : α → Bool} {r : Rd} {x : α} {r' : Rd}
    (h : (c.filter p).dec r = some (x, r')) : c.dec r = some (x, r') ∧ p x = true := by
  rw [filter_dec, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, hp⟩ := h
  split at hp
  · cases hp; exact ⟨hw, by assumption⟩
  · cases hp

end Svm.Bincode.Codec
