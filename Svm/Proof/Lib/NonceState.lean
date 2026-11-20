import Svm.Proof.Memory
import Svm.Proof.Lib.Bytes
import Svm.Spec.Program.System

/-!
# The nonce state as bytes

Where the fields of a stored nonce state are in an account's data: version
at 0, kind at 4, authority at 8, durable nonce at 40, fee at 72.  Stated for
what `NonceState.encode` writes (followed by anything) and for what
`NonceState.decode` accepts.
-/

namespace Svm

theorem BytesAt.left (a b : ByteArray) : BytesAt (a ++ b) 0 a := by
  have := BytesAt.middle ByteArray.empty a b
  simpa using this

namespace Bincode.Rd

/-! What the byte reader returns. -/

theorem take_some {r r' : Rd} {n : Nat} {x : ByteArray} (h : r.take n = some (x, r')) :
    r.pos + n ≤ r.b.size ∧ x = r.b.extract r.pos (r.pos + n) ∧ r' = { b := r.b, pos := r.pos + n } := by
  unfold take at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by omega, h.1.symm, h.2.symm⟩

theorem u32_some {r r' : Rd} {v : Nat} (h : r.u32 = some (v, r')) :
    r.pos + 4 ≤ r.b.size ∧ v = loadLE r.b r.pos 4 ∧ r' = { b := r.b, pos := r.pos + 4 } := by
  unfold u32 at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨x, r1⟩, ht, hv, hr⟩ := h
  obtain ⟨hb, hx, hr1⟩ := take_some ht
  refine ⟨hb, ?_, by rw [← hr, hr1]⟩
  rw [← hv, hx, loadLE_extract _ _ _ _ _ (by simp [ByteArray.size_extract]; omega)]
  simp

theorem u64_some {r r' : Rd} {v : Nat} (h : r.u64 = some (v, r')) :
    r.pos + 8 ≤ r.b.size ∧ r' = { b := r.b, pos := r.pos + 8 } := by
  unfold u64 at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨x, r1⟩, ht, _, hr⟩ := h
  obtain ⟨hb, _, hr1⟩ := take_some ht
  exact ⟨hb, by rw [← hr, hr1]⟩

theorem key_some {r r' : Rd} {k : Pubkey} (h : r.key = some (k, r')) :
    r.pos + 32 ≤ r.b.size ∧ r' = { b := r.b, pos := r.pos + 32 } := by
  unfold key at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨x, r1⟩, ht, _, _, _, hr⟩ := h
  obtain ⟨hb, _, hr1⟩ := take_some ht
  exact ⟨hb, by rw [← hr, hr1]⟩

end Bincode.Rd

namespace System.NonceState

open Bincode

/-- A little-endian field of `n` bytes holding `v`, as `encode` writes it. -/
def field (n v : Nat) : ByteArray := storeLE (ByteArray.mk (Array.replicate n 0)) 0 v n

theorem field_size (n v : Nat) : (field n v).size = n := by
  unfold field; rw [storeLE_size]; simp [ByteArray.size]

theorem loadLE_field (n v : Nat) : loadLE (field n v) 0 n = v % 256 ^ n := by
  unfold field
  exact loadLE_storeLE _ 0 v n (by simp [ByteArray.size])

theorem encode_eq (st : NonceState) :
    st.encode = match st.data with
      | none => field 4 st.version ++ field 4 0
      | some (auth, nonce, lps) =>
        field 4 st.version ++ field 4 1 ++ auth.bytes ++ nonce ++ field 8 lps := by
  unfold encode field
  rfl

/-- Where the fields are in what `encode` writes, whatever follows. -/
theorem encode_fields (st : NonceState) (tail : ByteArray) :
    loadLE (st.encode ++ tail) 0 4 = st.version % 256 ^ 4 ∧
    loadLE (st.encode ++ tail) 4 4 = (if st.data.isSome then 1 else 0) ∧
    ∀ auth nonce lps, st.data = some (auth, nonce, lps) → nonce.size = 32 →
      (st.encode ++ tail).extract 40 72 = nonce := by
  rw [encode_eq]
  cases hd : st.data with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    have h0 : BytesAt (field 4 st.version ++ field 4 0 ++ tail) 0 (field 4 st.version) :=
      (BytesAt.left _ _).append tail
    have h4 : BytesAt (field 4 st.version ++ field 4 0 ++ tail) 4 (field 4 0) := by
      have := BytesAt.middle (field 4 st.version) (field 4 0) tail
      rwa [field_size] at this
    refine ⟨?_, ?_, fun _ _ _ h => by cases h⟩
    · have := h0.loadLE_eq 0 4 (by simp [field_size])
      rw [Nat.zero_add] at this
      rw [this, loadLE_field]
    · have := h4.loadLE_eq 0 4 (by simp [field_size])
      rw [Nat.add_zero] at this
      rw [this, loadLE_field]
  | some p =>
    obtain ⟨auth, nonce, lps⟩ := p
    simp only [Option.isSome_some, ite_true]
    have h0 : BytesAt (field 4 st.version ++ field 4 1 ++ auth.bytes ++ nonce ++ field 8 lps ++ tail) 0
        (field 4 st.version) :=
      ((((BytesAt.left _ _).append _).append _).append _).append tail
    have h4 : BytesAt (field 4 st.version ++ field 4 1 ++ auth.bytes ++ nonce ++ field 8 lps ++ tail) 4
        (field 4 1) := by
      have := (((BytesAt.left (field 4 1) auth.bytes).prepend (field 4 st.version)))
      rw [field_size, ← ByteArray.append_assoc] at this
      exact ((this.append nonce).append _).append tail
    refine ⟨?_, ?_, ?_⟩
    · have := h0.loadLE_eq 0 4 (by simp [field_size])
      rw [Nat.zero_add] at this
      rw [this, loadLE_field]
    · have := h4.loadLE_eq 0 4 (by simp [field_size])
      rw [Nat.add_zero] at this
      rw [this, loadLE_field]
    · intro auth' nonce' lps' h hn
      cases h
      have h40 : BytesAt (field 4 st.version ++ field 4 1 ++ auth.bytes ++ nonce ++ field 8 lps ++ tail) 40
          nonce := by
        have := BytesAt.middle (field 4 st.version ++ field 4 1 ++ auth.bytes) nonce (field 8 lps)
        rw [show (field 4 st.version ++ field 4 1 ++ auth.bytes).size = 40 by
          simp [ByteArray.size_append, field_size, auth.size_eq]] at this
        exact this.append tail
      have := h40.extract
      rw [hn] at this
      exact this

/-- What `decode` accepts as an initialized state: at least 80 bytes, kind
1, the version (at most 1) and the nonce at their offsets. -/
theorem decode_data {d : ByteArray} {s : NonceState} {auth : Pubkey} {nonce : ByteArray} {lps : Nat}
    (h : decode d = some s) (hd : s.data = some (auth, nonce, lps)) :
    80 ≤ d.size ∧ s.version = loadLE d 0 4 ∧ s.version ≤ 1 ∧ loadLE d 4 4 = 1 ∧
      nonce = d.extract 40 72 := by
  unfold decode at h
  simp only [bind, pure] at h
  cases h1 : ({ b := d } : Rd).u32 with
  | none => simp [h1] at h
  | some p1 =>
    obtain ⟨ver, r1⟩ := p1
    obtain ⟨_, hver, hr1⟩ := Rd.u32_some h1
    simp only [h1, Option.bind_some] at h
    split at h
    · simp at h
    · rename_i hle
      cases h2 : r1.u32 with
      | none => simp [h2] at h
      | some p2 =>
        obtain ⟨kind, r2⟩ := p2
        obtain ⟨_, hkind, hr2⟩ := Rd.u32_some h2
        simp only [h2, Option.bind_some] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          cases hd
        · cases h3 : r2.key with
          | none => simp [h3] at h
          | some p3 =>
            obtain ⟨k, r3⟩ := p3
            obtain ⟨_, hr3⟩ := Rd.key_some h3
            simp only [h3, Option.bind_some] at h
            cases h4 : r3.take 32 with
            | none => simp [h4] at h
            | some p4 =>
              obtain ⟨nn, r4⟩ := p4
              obtain ⟨_, hnn, hr4⟩ := Rd.take_some h4
              simp only [h4, Option.bind_some] at h
              cases h5 : r4.u64 with
              | none => simp [h5] at h
              | some p5 =>
                obtain ⟨l, r5⟩ := p5
                obtain ⟨hb5, _⟩ := Rd.u64_some h5
                simp only [h5, Option.bind_some, Option.some.injEq] at h
                subst h
                simp only [Option.some.injEq, Prod.mk.injEq] at hd
                subst hr1 hr2 hr3 hr4
                simp only [Nat.zero_add] at *
                refine ⟨by omega, hver, by omega, by rw [← hkind], ?_⟩
                rw [← hd.2.1, hnn]
        · simp at h

/-- All-zero data holds zero in every little-endian field. -/
theorem _root_.Svm.loadLE_allZero {d : ByteArray} (h : d.AllZero) (off n : Nat) : loadLE d off n = 0 := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    have hb : d.get! off = 0 := by
      by_cases hlt : off < d.size
      · have : d.get! off = d.data[off] := by simp [ByteArray.get!, hlt, getElem!_pos]
        rw [this]
        exact h _ (Array.getElem_mem (xs := d.data) hlt)
      · simp [ByteArray.get!, hlt]
        rfl
    simp [loadLE, hb, ih]

end System.NonceState
end Svm
