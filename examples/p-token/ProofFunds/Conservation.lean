import ProofFunds.Funding
import ProofFunds.WordBalance
import Svm.Examples.PTokenAny.MintTo
import Svm.Examples.PTokenAny.MintToChecked
import Svm.Examples.PTokenAny.Burn
import Svm.Examples.PTokenAny.BurnChecked

/-! Apply the same arithmetic as the bank proof to the ptoken branch's
any-input instruction theorems. Record offsets come from the initial
buffer, including when two arguments name the same physical record. -/
namespace Svm.Examples.PToken.Any

open Svm.Examples.Elf.PToken

/-- A self-transfer preserves its one balance. For distinct records the
bank inventory bounds their opening sum, which makes both changes exact. -/
def ExactTransfer (b out : ByteArray) (src dst : Nat) (amount : U64) : Prop :=
  amount ≤ Token.amount b src ∧
  (dst = src → Token.amount out src = Token.amount b src) ∧
  (dst ≠ src → (Token.amount b src).toNat + (Token.amount b dst).toNat < 2^64 →
    (Token.amount out src).toNat + amount.toNat = (Token.amount b src).toNat ∧
    (Token.amount out dst).toNat = (Token.amount b dst).toNat + amount.toNat)

private theorem exact_transfer {b out : ByteArray} {src dst : Nat} {amount : U64}
    (funded : amount ≤ Token.amount b src)
    (same : dst = src → Token.amount out src = Token.amount b src)
    (moved : dst ≠ src → Token.amount out src = Token.amount b src - amount ∧
      Token.amount out dst = Token.amount b dst + amount) : ExactTransfer b out src dst amount := by
  refine ⟨funded, same, fun apart bounded => ?_⟩
  obtain ⟨debit, credit⟩ := moved apart
  rw [debit, credit]
  exact WordBalance.transfer funded bounded

theorem Transfer.exactAmounts : OnSuccess prog Transfer.Called fun b out =>
    Transfer.Authorized b ∧ ExactTransfer b out (Transfer.source b) (Transfer.destination b) (Transfer.toMove b) := by
  intro E m n last env entry call run ok
  obtain ⟨approved, same, moved⟩ := Transfer.sound env entry call.1 call.2 run ok
  exact ⟨approved, exact_transfer (Transfer.funded E m n last env entry call run ok) same moved⟩

theorem TransferChecked.exactAmounts : OnSuccess prog TransferChecked.Called fun b out =>
    TransferChecked.Authorized b ∧
    ExactTransfer b out (TransferChecked.source b) (TransferChecked.destination b) (TransferChecked.toMove b) := by
  intro E m n last env entry call run ok
  obtain ⟨approved, same, moved⟩ := TransferChecked.sound env entry call.1 call.2 run ok
  exact ⟨approved, exact_transfer (TransferChecked.funded E m n last env entry call run ok) same moved⟩

/-- The mint and holder increase by the issued quantity as natural numbers.
The program checks space in the supply word. The holder bound is supplied
by an inventory of the mint. -/
def ExactMint (b out : ByteArray) (mint dst : Nat) (amount : U64) : Prop :=
  (Token.amount b dst).toNat ≤ (Mint.supply b mint).toNat →
    (Token.amount out dst).toNat = (Token.amount b dst).toNat + amount.toNat ∧
    (Mint.supply out mint).toNat = (Mint.supply b mint).toNat + amount.toNat

private theorem exact_mint {b out : ByteArray} {mint dst : Nat} {amount : U64}
    (checked : Mint.supply b mint ≤ Mint.supply b mint + amount)
    (issued : Mint.supply out mint = Mint.supply b mint + amount)
    (credited : Token.amount out dst = Token.amount b dst + amount) : ExactMint b out mint dst amount := by
  intro covered
  rw [credited, issued]
  exact WordBalance.mint covered (WordBalance.add_fits_of_le_sum checked)

theorem MintTo.exactAmounts : OnSuccess prog MintTo.Called fun b out =>
    MintTo.Authorized b ∧ ExactMint b out (MintTo.mint b) (MintTo.destination b) (MintTo.amount b) := by
  intro E m n last env entry call run ok
  obtain ⟨checked, issued, credited⟩ := MintTo.minted E m n last env entry call run ok
  exact ⟨MintTo.authorized E m n last env entry call run ok, exact_mint checked issued credited⟩

theorem MintToChecked.exactAmounts : OnSuccess prog MintToChecked.Called fun b out =>
    MintToChecked.Authorized b ∧
    ExactMint b out (MintToChecked.mint b) (MintToChecked.destination b) (MintToChecked.amount b) := by
  intro E m n last env entry call run ok
  obtain ⟨checked, issued, credited⟩ := MintToChecked.minted E m n last env entry call run ok
  exact ⟨MintToChecked.authorized E m n last env entry call run ok, exact_mint checked issued credited⟩

/-- A holder covered by its mint's supply loses precisely what is redeemed
from supply. The burn instruction itself checks the opening holder balance. -/
def ExactBurn (b out : ByteArray) (src mint : Nat) (amount : U64) : Prop :=
  (Token.amount b src).toNat ≤ (Mint.supply b mint).toNat →
    (Token.amount out src).toNat + amount.toNat = (Token.amount b src).toNat ∧
    (Mint.supply out mint).toNat + amount.toNat = (Mint.supply b mint).toNat

private theorem exact_burn {b out : ByteArray} {src mint : Nat} {amount : U64}
    (funded : amount ≤ Token.amount b src)
    (debited : Token.amount out src = Token.amount b src - amount)
    (redeemed : Mint.supply out mint = Mint.supply b mint - amount) : ExactBurn b out src mint amount := by
  intro covered
  rw [debited, redeemed]
  exact WordBalance.burn covered funded

theorem Burn.exactAmounts : OnSuccess prog Burn.Called fun b out =>
    Burn.Authorized b ∧ ExactBurn b out (Burn.source b) (Burn.mint b) (Burn.amount b) := by
  intro E m n last env entry call run ok
  obtain ⟨funded, debited, redeemed⟩ := Burn.burned E m n last env entry call run ok
  exact ⟨Burn.authorized E m n last env entry call run ok, exact_burn funded debited redeemed⟩

theorem BurnChecked.exactAmounts : OnSuccess prog BurnChecked.Called fun b out =>
    BurnChecked.Authorized b ∧ ExactBurn b out (BurnChecked.source b) (BurnChecked.mint b) (BurnChecked.amount b) := by
  intro E m n last env entry call run ok
  obtain ⟨funded, debited, redeemed⟩ := BurnChecked.burned E m n last env entry call run ok
  exact ⟨BurnChecked.authorized E m n last env entry call run ok, exact_burn funded debited redeemed⟩

end Svm.Examples.PToken.Any
