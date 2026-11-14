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

end Pubkey
end Svm
