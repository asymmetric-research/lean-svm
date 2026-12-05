import Svm.Spec.Basic

/-!
# Account addresses

A `Pubkey` is 32 bytes.  Carrying the length as a proof keeps every
serialization that embeds an address size-correct by construction.
-/

namespace Svm

structure Pubkey where
  bytes : ByteArray
  size_eq : bytes.size = 32

namespace Pubkey

instance : DecidableEq Pubkey := fun a b =>
  if h : a.bytes = b.bytes then isTrue (by cases a; cases b; simp_all)
  else isFalse (fun e => h (e ▸ rfl))

instance : Inhabited Pubkey := ⟨⟨ByteArray.mk (Array.replicate 32 0), rfl⟩⟩

/-- The all-zero address (the system program). -/
def zero : Pubkey := default

def ofBytes? (b : ByteArray) : Option Pubkey :=
  if h : b.size = 32 then some ⟨b, h⟩ else none

/-! Addresses are ordered lexicographically by their bytes: the order of an
`AddressMap`'s keys, of the vote snapshot and of the leader schedule's
stake ties. -/

instance : Ord Pubkey := ⟨compareOn Pubkey.bytes⟩
instance : LT Pubkey := ⟨fun a b => a.bytes < b.bytes⟩
instance (a b : Pubkey) : Decidable (a < b) := ByteArray.decidableLT a.bytes b.bytes

instance : Std.TransOrd Pubkey := inferInstanceAs (Std.TransCmp (compareOn Pubkey.bytes))

instance : Std.LawfulEqOrd Pubkey where
  eq_of_compare := by
    intro a b h
    obtain ⟨a, _⟩ := a
    obtain ⟨b, _⟩ := b
    obtain rfl : a = b := Std.LawfulEqOrd.compare_eq_iff_eq.mp h
    rfl

end Pubkey
end Svm
