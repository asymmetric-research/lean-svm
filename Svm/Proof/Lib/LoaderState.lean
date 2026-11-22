import Svm.Proof.Codec
import Svm.Spec.Runtime.LoaderState

/-!
# The upgradeable loader's account state as bytes

`decode_eq` and `encode_eq` restate the codec-built decoder and encoder as
they were written out by hand before codecs, at the offsets Firedancer's
`fd_bpf_state_decode` reads; `decode_encode` is the round trip.
-/

namespace Svm.LoaderState

open Bincode Codec

/-- An `Option<Pubkey>` at `off`: tag byte 0, or tag byte 1 and the key. -/
def optKeyAt (d : ByteArray) (off : Nat) : Option (Option Pubkey) :=
  if d.size < off + 1 then none
  else match (d.get! off).toNat with
    | 0 => some none
    | 1 => if d.size < off + 33 then none else (Pubkey.ofBytes? (d.extract (off + 1) (off + 33))).map some
    | _ => none

/-- The bytes of an `Option<Pubkey>`. -/
def optKeyBytes : Option Pubkey → ByteArray
  | none => ByteArray.mk #[0]
  | some k => ByteArray.mk #[1] ++ k.bytes

theorem option_key_dec (d : ByteArray) (off : Nat) :
    ((option key).dec { b := d, pos := off }).map (·.1) = optKeyAt d off := by
  rw [option_dec, optKeyAt]
  by_cases h : d.size < off + 1
  · simp [h]
  · simp only [h, ite_false]
    rcases (d.get! off).toNat with _ | _ | t
    · rfl
    · rw [key_dec, show off + 1 + 32 = off + 33 by omega]
      by_cases h' : d.size < off + 33
      · simp [h']
      · simp only [h', ite_false]
        cases Pubkey.ofBytes? (d.extract (off + 1) (off + 33)) <;> rfl
    · rfl

theorem option_key_enc (a : Option Pubkey) : (option key).enc a = optKeyBytes a := by
  cases a with
  | none => rfl
  | some k => rfl

/-- The decoder: a `u32` tag at 0, then the variant's fields. -/
theorem decode_eq (d : ByteArray) : decode d =
    if d.size < 4 then none
    else match loadLE d 0 4 with
      | 0 => some .uninitialized
      | 1 => (optKeyAt d 4).map .buffer
      | 2 => if d.size < 36 then none else (Pubkey.ofBytes? (d.extract 4 36)).map .program
      | 3 => if d.size < 12 then none else (optKeyAt d 12).map (.programData (loadLE d 4 8))
      | _ => none := by
  simp only [decode, Codec.decode, codec, variants_dec, show u32 = uint 4 from rfl, uint_dec, Nat.zero_add]
  by_cases h : d.size < 4
  · simp [h]
  · simp only [h, ite_false, Option.bind_some]
    generalize loadLE d 0 4 = t
    match t with
    | 0 => rfl
    | 1 =>
      simp only [List.find?, Nat.reduceBEq]
      rw [← option_key_dec]
      cases (option key).dec { b := d, pos := 4 } <;> rfl
    | 2 =>
      simp only [List.find?, Nat.reduceBEq]
      rw [key_dec]
      by_cases h' : d.size < 36
      · simp [h']
      · simp only [h', ite_false]
        cases Pubkey.ofBytes? (d.extract 4 36) <;> rfl
    | 3 =>
      simp only [List.find?, Nat.reduceBEq]
      rw [prod_dec, show u64 = uint 8 from rfl, uint_dec]
      by_cases h' : d.size < 12
      · simp [h']
      · simp only [h', ite_false, Option.bind_some]
        rw [← option_key_dec]
        cases (option key).dec { b := d, pos := 12 } <;> rfl
    | t + 4 => simp [List.find?]

/-- The encoder: the `u32` tag of the variant, then its fields. -/
theorem encode_eq (s : LoaderState) : encode s = match s with
    | .uninitialized => Bytes.le 4 0
    | .buffer auth => Bytes.le 4 1 ++ optKeyBytes auth
    | .program pd => Bytes.le 4 2 ++ pd.bytes
    | .programData slot auth => Bytes.le 4 3 ++ Bytes.le 8 slot ++ optKeyBytes auth := by
  cases s with
  | uninitialized => exact ByteArray.append_empty
  | buffer a =>
    show Bytes.le 4 1 ++ (option key).enc a = _
    rw [option_key_enc]
  | program k => rfl
  | programData slot a =>
    show Bytes.le 4 3 ++ (Bytes.le 8 slot ++ (option key).enc a) = _
    rw [option_key_enc]
    simp only [ByteArray.append_assoc]

/-- Every state whose slot fits in a `u64` reads back from its encoding. -/
theorem codec_reads (s : LoaderState) (fits : ∀ slot a, s = .programData slot a → slot < 2 ^ 64) :
    codec.Reads s := by
  have optKey : ∀ a : Option Pubkey, (option key).Reads a := fun _ => option_reads fun k _ => key_reads k
  cases s with
  | uninitialized =>
    exact variants_reads 0 (by simp) (x := ()) rfl rfl rfl (uint_reads (by decide)) (unit_reads ())
  | buffer a =>
    exact variants_reads 1 (by simp) (x := a) rfl rfl rfl (uint_reads (by decide)) (optKey a)
  | program k =>
    exact variants_reads 2 (by simp) (x := k) rfl rfl rfl (uint_reads (by decide)) (key_reads k)
  | programData slot a =>
    exact variants_reads 3 (by simp) (x := (slot, a)) rfl rfl rfl (uint_reads (by decide))
      (prod_reads (uint_reads (by simpa using fits slot a rfl)) (optKey a))

theorem decode_encode (s : LoaderState) (fits : ∀ slot a, s = .programData slot a → slot < 2 ^ 64)
    (rest : ByteArray) : decode (encode s ++ rest) = some s :=
  decode_append (codec_reads s fits) rest

end Svm.LoaderState
