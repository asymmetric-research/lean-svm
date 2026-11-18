import Svm.Proof.AccountTotals
import Svm.Proof.ByteFrame
import Svm.Examples.PToken.TransferReadback

/-! Observe token holdings directly in account bytes. Frozen accounts still
hold tokens. Transaction slots occur once, independently of instruction aliases. -/
namespace Svm.Examples.PToken
open FlatTransfer

namespace Ledger

/-- Mint of a live token account owned by this program. The state tag is
initialized (1) or frozen (2). Mint and multisig records have other lengths. -/
def mintOf? (program : Pubkey) (a : Account) : Option Pubkey :=
  if a.owner = program ∧ a.data.size = tokenAccountSize ∧
      (loadLE a.data 108 1 = 1 ∨ loadLE a.data 108 1 = 2) then
    Pubkey.ofBytes? (a.data.extract 0 32)
  else none

/-- An account's contribution to the circulating balance of one mint. -/
def holding (program mint : Pubkey) (a : Account) : Nat :=
  if mintOf? program a = some mint then (readU64LE a.data amountOffset).toNat else 0

def total (program mint : Pubkey) (accounts : Array Account) : Nat :=
  AccountTable.total (holding program mint) accounts

/-- The runtime marks the instructions sysvar in the last two bytes. Even
for a 165-byte account, that store misses every field used to value holdings. -/
theorem holding_mark (program mint : Pubkey) (a : Account) (index : Nat) :
    holding program mint {a with data := storeLE a.data (a.data.size-2) (index%65536) 2} = holding program mint a := by
  by_cases length : a.data.size = tokenAccountSize
  · have n : a.data.size = 165 := length
    have frame := ByteFrame.store a.data (a.data.size-2) (index%65536) 2
    have state := frame.read 108 1 (by omega) (by unfold ByteFrame.span; omega)
    have amount := frame.read amountOffset 8 (by unfold amountOffset; omega)
      (by unfold ByteFrame.span amountOffset; omega)
    have key := frame.slice_eq 0 32 (by omega) (by unfold ByteFrame.span; omega)
    simp only [holding, mintOf?, storeLE_size, state, readU64LE_toNat, amount, key]
  · simp [holding, mintOf?, length]

/-- Facts that identify an account even if its amount changes. -/
structure TokenAccount (a : Account) (program mint : Pubkey) : Prop where
  owned : a.owner = program
  length : a.data.size = tokenAccountSize
  state : loadLE a.data 108 1 = 1 ∨ loadLE a.data 108 1 = 2
  mintAt : BytesAt a.data 0 mint.bytes

theorem TokenAccount.mintOf {a : Account} {program mint : Pubkey} (h : TokenAccount a program mint) :
    mintOf? program a = some mint := by
  have bytes := h.mintAt.extract
  rw [mint.size_eq] at bytes
  simp [mintOf?, h.owned, h.length, h.state, bytes, Pubkey.ofBytes?, mint.size_eq]

theorem TokenAccount.after_amount {a : Account} {program mint : Pubkey} (h : TokenAccount a program mint)
    {data : ByteArray} (frame : ByteFrame a.data data (ByteFrame.span amountOffset 8)) :
    TokenAccount {a with data} program mint := by
  have state := frame.read 108 1 (by rw [h.length]; decide) (by
    intro i
    simp only [ByteFrame.span, amountOffset]
    omega)
  refine ⟨h.owned, frame.size_eq.trans h.length, state ▸ h.state, frame.keep h.mintAt ?_⟩
  intro i
  simp only [ByteFrame.span, mint.size_eq, amountOffset]
  omega

end Ledger

/-- Restrict the VM's two-store footprint to each account's own data.
In account coordinates both writes are the eight-byte amount at offset 64. -/
theorem FlatTransfer.FieldsUpdated.account_frames {b out src dst : ByteArray} {amount : U64}
    (change : FieldsUpdated b out amount) (source : BytesAt b sourceDataOffset src)
    (dest : BytesAt b destDataOffset dst) (slen : src.size = tokenAccountSize)
    (dlen : dst.size = tokenAccountSize) :
    ByteFrame src (out.extract sourceDataOffset (sourceDataOffset+tokenAccountSize)) (ByteFrame.span amountOffset 8) ∧
    ByteFrame dst (out.extract destDataOffset (destDataOffset+tokenAccountSize)) (ByteFrame.span amountOffset 8) := by
  let writes := fun i => ByteFrame.span sourceOffset 8 i ∨ ByteFrame.span destOffset 8 i
  have frame : ByteFrame b out writes := by
    refine ⟨change.2.2.1, ?_⟩
    intro i room disjoint
    change ¬ ((sourceOffset ≤ i ∧ i < sourceOffset+8) ∨ (destOffset ≤ i ∧ i < destOffset+8)) at disjoint
    exact change.2.2.2 i room (by omega) (by omega)
  have slice (start : Nat) (data : ByteArray) (atData : BytesAt b start data)
      (len : data.size = tokenAccountSize)
      (onlyAmount : ∀ i < data.size, writes (start+i) → ByteFrame.span amountOffset 8 i) :
      ByteFrame data (out.extract start (start+tokenAccountSize)) (ByteFrame.span amountOffset 8) := by
    have f := frame.extract start (start+tokenAccountSize)
    rw [← len, atData.extract, len] at f
    exact f.weaken onlyAmount
  constructor
  · apply slice _ _ source slen
    rw [slen]
    unfold writes ByteFrame.span
    dsimp [tokenAccountSize, sourceOffset, destOffset, sourceDataOffset, destDataOffset, amountOffset]
    omega
  · apply slice _ _ dest dlen
    rw [dlen]
    unfold writes ByteFrame.span
    dsimp [tokenAccountSize, sourceOffset, destOffset, sourceDataOffset, destDataOffset, amountOffset]
    omega

end Svm.Examples.PToken
