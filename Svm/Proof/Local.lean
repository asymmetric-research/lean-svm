import Svm.Proof.Codec

/-!
# Codecs that read only what follows them

`Codec.Local dec`: a read looks only at the bytes from its position on.  It
stays in its buffer and moves forward, and in a buffer of the same size with
the same bytes from that position on it reads the same value and stops at the
same place.  So a write in front of a field leaves the field, and every field
after it, as it was, whatever their lengths.
-/

namespace Svm.Bincode

/-- `b'` is `b` from `pos` on: the same size, and the same bytes there. -/
def SameFrom (b b' : ByteArray) (pos : Nat) : Prop :=
  b'.size = b.size ∧ ∀ i, pos ≤ i → b'.get! i = b.get! i

namespace SameFrom

theorem mono {b b' : ByteArray} {p q : Nat} (h : SameFrom b b' p) (hpq : p ≤ q) : SameFrom b b' q :=
  ⟨h.1, fun i hi => h.2 i (Nat.le_trans hpq hi)⟩

theorem loadLE_eq {b b' : ByteArray} {pos : Nat} (h : SameFrom b b' pos) (n : Nat) :
    loadLE b' pos n = loadLE b pos n :=
  loadLE_congr pos n fun i lo _ => h.2 i lo

theorem extract_eq {b b' : ByteArray} {pos : Nat} (h : SameFrom b b' pos) (stop : Nat) :
    b'.extract pos stop = b.extract pos stop := by
  apply bytes_eq_of_loadLE (by simp only [ByteArray.size_extract, h.1])
  intro k hk
  have hk' : k < (b.extract pos stop).size := by simpa only [ByteArray.size_extract, h.1] using hk
  simp only [Svm.loadLE, Nat.mul_zero, Nat.add_zero]
  rw [getByte_extract _ _ _ _ hk, getByte_extract _ _ _ _ hk', h.2 _ (Nat.le_add_right _ _)]

/-- A store before `pos` keeps the bytes from `pos` on. -/
theorem storeLE (b : ByteArray) {w n pos : Nat} (value : Nat) (h : w + n ≤ pos) :
    SameFrom b (Svm.storeLE b w value n) pos :=
  ⟨storeLE_size .., fun _ hi => getByte_storeLE_outside _ _ _ _ _ (Or.inr (Nat.le_trans h hi))⟩

end SameFrom

namespace Codec

/-- `dec` reads only the bytes from its position on: it stays in its buffer and
moves forward, and where the bytes from its position on are the same, it reads
the same value and stops at the same place. -/
def Local (dec : Rd → Option (α × Rd)) : Prop :=
  ∀ b b' pos, SameFrom b b' pos →
    (∀ w, dec { b, pos } = some w → w.2.b = b ∧ pos ≤ w.2.pos) ∧
    dec { b := b', pos } = (dec { b, pos }).map fun w => (w.1, { b := b', pos := w.2.pos })

/-- What a local read gives in a buffer that is the same from its position on. -/
theorem Local.dec_eq {dec : Rd → Option (α × Rd)} (h : Local dec) {b b' : ByteArray} {pos : Nat}
    (hs : SameFrom b b' pos) :
    dec { b := b', pos } = (dec { b, pos }).map fun w => (w.1, { b := b', pos := w.2.pos }) :=
  (h b b' pos hs).2

theorem pure_local (x : α) : Local fun r => some (x, r) := by
  intro b b' pos _
  refine ⟨fun w h => ?_, rfl⟩
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨rfl, Nat.le_refl _⟩

theorem none_local : Local fun _ => (none : Option (α × Rd)) := by
  intro _ _ _ _
  refine ⟨fun _ h => ?_, rfl⟩
  cases h

theorem Local.bind {f : Rd → Option (α × Rd)} {g : α × Rd → Option (β × Rd)} (hf : Local f)
    (hg : ∀ x, Local fun r => g (x, r)) : Local fun r => (f r).bind g := by
  intro b b' pos h
  obtain ⟨sf, ef⟩ := hf b b' pos h
  simp only [ef]
  cases hw : f { b, pos } with
  | none => simp
  | some w =>
    obtain ⟨x, ⟨bw, q⟩⟩ := w
    obtain ⟨hb, hq⟩ := sf _ hw
    dsimp only at hb hq
    subst hb
    obtain ⟨sg, eg⟩ := hg x bw b' q (h.mono hq)
    simp only [Option.map_some, Option.bind_some]
    exact ⟨fun w' hw' => ⟨(sg w' hw').1, Nat.le_trans hq (sg w' hw').2⟩, eg⟩

/-- A local read followed by a local continuation, in a buffer that is the same from its position on. -/
theorem Local.bind_eq {f : Rd → Option (α × Rd)} {g : α × Rd → Option (β × Rd)} (hf : Local f)
    (hg : ∀ x, Local fun r => g (x, r)) {b b' : ByteArray} {pos : Nat} (hs : SameFrom b b' pos) :
    (f { b := b', pos }).bind g = ((f { b, pos }).bind g).map fun w => (w.1, { b := b', pos := w.2.pos }) :=
  (hf.bind hg).dec_eq hs

theorem Local.map {f : Rd → Option (α × Rd)} (hf : Local f) (g : α → β) :
    Local fun r => (f r).map fun w => (g w.1, w.2) := by
  intro b b' pos h
  obtain ⟨sf, ef⟩ := hf b b' pos h
  simp only [ef]
  cases hw : f { b, pos } with
  | none => simp
  | some w =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun w' hw' => by subst hw'; exact sf w hw, trivial⟩

/-- A piece that reads `w` bytes, with a value that depends only on the bytes from its position on. -/
theorem local_of_width {dec : Rd → Option (α × Rd)} (w : Nat) (read : ByteArray → Nat → Option α)
    (hd : ∀ b pos, dec { b, pos } =
      if b.size < pos + w then none else (read b pos).map fun x => (x, { b, pos := pos + w }))
    (hr : ∀ b b' pos, SameFrom b b' pos → read b' pos = read b pos) : Local dec := by
  intro b b' pos h
  rw [hd, hd, h.1, hr _ _ _ h]
  by_cases hs : b.size < pos + w
  · simp [hs]
  · simp only [hs, ite_false]
    cases read b pos with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun w' hw' => by subst hw'; exact ⟨rfl, Nat.le_add_right _ _⟩, trivial⟩

theorem uint_local (n : Nat) : Local (uint n).dec :=
  local_of_width n (fun b pos => some (loadLE b pos n)) (fun _ _ => rfl) fun _ _ _ h => by rw [h.loadLE_eq]

theorem bytes_local (n : Nat) : Local (bytes n).dec :=
  local_of_width n (fun b pos => some (b.extract pos (pos + n))) (fun _ _ => rfl)
    fun _ _ _ h => by rw [h.extract_eq]

theorem key_local : Local key.dec :=
  local_of_width 32 (fun b pos => some (keyAt b pos)) (fun b pos => by rw [key_dec_at]; split <;> rfl)
    fun _ _ _ h => by simp only [keyAt, h.extract_eq]

theorem bool_local : Local bool.dec :=
  local_of_width 1 (fun b pos => if (b.get! pos).toNat > 1 then none else some ((b.get! pos).toNat == 1))
    (fun b pos => by rw [bool_dec]; split <;> (try split) <;> rfl)
    fun _ _ pos h => by rw [h.2 pos (Nat.le_refl _)]

theorem map_local {c : Codec α} (hc : Local c.dec) (f : α → β) (g : β → α) : Local (c.map f g).dec :=
  hc.map f

theorem prod_local {a : Codec α} {c : Codec β} (ha : Local a.dec) (hc : Local c.dec) : Local (a.prod c).dec :=
  ha.bind fun x => hc.bind fun y => pure_local (x, y)

theorem many_local {f : Rd → Option (α × Rd)} (hf : Local f) : ∀ n, Local (Rd.many f n)
  | 0 => pure_local #[]
  | n + 1 => (many_local hf n).bind fun xs => hf.bind fun x => pure_local (xs.push x)

theorem vec_local {c : Codec α} (hc : Local c.dec) (max : Nat) : Local (vec max c).dec := by
  have e : (vec max c).dec = fun r => (Rd.u64 r).bind fun w => if w.1 > max then none else Rd.many c.dec w.1 w.2 := by
    funext r
    show Rd.vec max c.dec r = _
    unfold Rd.vec
    simp only [Option.bind_eq_bind, Option.bind_none]
  rw [e]
  refine (uint_local 8).bind fun n => ?_
  by_cases h : n > max
  · simpa only [h, ite_true] using none_local
  · simpa only [h, ite_false] using many_local hc n

theorem option_local {c : Codec α} (hc : Local c.dec) : Local (option c).dec := by
  have e : (option c).dec = fun r => ((uint 1).dec r).bind fun w =>
      match w.1 with
      | 0 => some (none, w.2)
      | 1 => (c.dec w.2).bind fun w' => some (some w'.1, w'.2)
      | _ => none := by
    funext r
    exact optional_dec _ c r
  rw [e]
  refine (uint_local 1).bind fun t => ?_
  rcases t with _ | _ | t
  · exact pure_local none
  · exact hc.bind fun x => pure_local (some x)
  · exact none_local

namespace Fields

theorem pure_local (x : a) : Local (pure x : Fields s a).dec := Codec.pure_local x

theorem bind_local {p : Fields s a} {f : a → Fields s β} (hp : Local p.dec) (hf : ∀ x, Local (f x).dec) :
    Local (p >>= f).dec :=
  Local.bind hp fun x => hf x

theorem field_local {get : s → a} {c : Codec a} (hc : Local c.dec) : Local (field get c).dec := hc

end Fields

theorem record_local {p : Fields s s} (hp : Local p.dec) : Local (record p).dec := hp

theorem u8_local : Local u8.dec := uint_local 1
theorem u16_local : Local u16.dec := uint_local 2
theorem u32_local : Local u32.dec := uint_local 4
theorem u64_local : Local u64.dec := uint_local 8
theorem u128_local : Local u128.dec := uint_local 16

/-- `Local` for a codec put together from the pieces above.  It matches the
pieces as written, so a codec defined by name is unfolded first, and it
reduces the reader pairs that `Local.bind` leaves.  A binder is introduced
last, since `intro` would unfold `Local` itself. -/
macro "codec_local" : tactic => `(tactic| with_reducible repeat' first
  | exact pure_local _
  | exact Fields.pure_local _
  | exact uint_local _
  | exact u8_local
  | exact u16_local
  | exact u32_local
  | exact u64_local
  | exact u128_local
  | exact key_local
  | exact bytes_local _
  | exact bool_local
  | dsimp only
  | apply option_local
  | apply vec_local
  | apply map_local
  | apply prod_local
  | apply record_local
  | apply Fields.field_local
  | apply Fields.bind_local
  | apply Local.bind
  | intro _)

end Codec
end Svm.Bincode
