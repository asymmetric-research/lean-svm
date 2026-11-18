import Svm.Spec.Basic

/-!
Arithmetic obligations for p-token. These are universal word-level proofs,
not a refinement proof for its ELF. In particular, the supply hypothesis
must be established by initialization and preserved by EVERY instruction.
The equations use Nat totals, so modular wraparound cannot mask a loss.
-/
namespace Svm.Examples.PToken

/-- The other live accounts of this mint contribute `rest` tokens. Native
accounts require a separate lamport-backing invariant. -/
def SupplyInvariant (source destination supply : U64) (rest : Nat) : Prop :=
  source.toNat + destination.toNat + rest = supply.toNat

theorem transfer_credit_fits (source destination supply amount : U64) (rest : Nat)
    (hinv : SupplyInvariant source destination supply rest)
    (henough : amount ≤ source) : destination.toNat + amount.toNat < 2 ^ 64 := by
  have hs := supply.toNat_lt
  change amount.toNat ≤ source.toNat at henough
  unfold SupplyInvariant at hinv
  omega

/-- Exact debits and credits, in mathematical integers, for all u64 amounts.
This justifies unchecked destination addition only under the global invariant. -/
theorem transfer_conserves (source destination supply amount : U64) (rest : Nat)
    (hinv : SupplyInvariant source destination supply rest)
    (henough : amount ≤ source) :
    (source - amount).toNat + amount.toNat = source.toNat ∧
    (destination + amount).toNat = destination.toNat + amount.toNat ∧
    SupplyInvariant (source - amount) (destination + amount) supply rest := by
  change (source - amount).toNat + amount.toNat = source.toNat ∧
    (destination + amount).toNat = destination.toNat + amount.toNat ∧
    (source - amount).toNat + (destination + amount).toNat + rest = supply.toNat
  rw [UInt64.toNat_sub_of_le _ _ henough, UInt64.toNat_add,
    Nat.mod_eq_of_lt (transfer_credit_fits source destination supply amount rest hinv henough)]
  change amount.toNat ≤ source.toNat at henough
  unfold SupplyInvariant at hinv
  omega

/-- Burning decreases both the account and supply by exactly the requested
amount; authorization is a separate obligation. -/
theorem burn_conserves (source destination supply amount : U64) (rest : Nat)
    (hinv : SupplyInvariant source destination supply rest)
    (henough : amount ≤ source) :
    (source - amount).toNat + amount.toNat = source.toNat ∧
    (supply - amount).toNat + amount.toNat = supply.toNat ∧
    SupplyInvariant (source - amount) destination (supply - amount) rest := by
  have hs : amount ≤ supply := by
    change amount.toNat ≤ supply.toNat
    change amount.toNat ≤ source.toNat at henough
    unfold SupplyInvariant at hinv
    omega
  unfold SupplyInvariant at *
  rw [UInt64.toNat_sub_of_le _ _ henough, UInt64.toNat_sub_of_le _ _ hs]
  change amount.toNat ≤ source.toNat at henough
  change amount.toNat ≤ supply.toNat at hs
  omega

/-- A checked supply increase also bounds the credited token account. -/
theorem mint_conserves (source destination supply amount : U64) (rest : Nat)
    (hinv : SupplyInvariant source destination supply rest)
    (hfits : supply.toNat + amount.toNat < 2 ^ 64) :
    (destination + amount).toNat = destination.toNat + amount.toNat ∧
    (supply + amount).toNat = supply.toNat + amount.toNat ∧
    SupplyInvariant source (destination + amount) (supply + amount) rest := by
  have hd : destination.toNat + amount.toNat < 2 ^ 64 := by
    unfold SupplyInvariant at hinv
    omega
  unfold SupplyInvariant at *
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hd, UInt64.toNat_add, Nat.mod_eq_of_lt hfits]
  omega

/-- Wrapped SOL transfer preserves backing, including the rent reserve. -/
theorem native_transfer_backing (tokens lamports amount : U64) (reserve : Nat)
    (hbacked : tokens.toNat + reserve ≤ lamports.toNat)
    (henough : amount ≤ tokens) :
    (tokens - amount).toNat + reserve ≤ (lamports - amount).toNat := by
  have hl : amount ≤ lamports := by
    change amount.toNat ≤ lamports.toNat
    change amount.toNat ≤ tokens.toNat at henough
    omega
  rw [UInt64.toNat_sub_of_le _ _ henough, UInt64.toNat_sub_of_le _ _ hl]
  change amount.toNat ≤ tokens.toNat at henough
  omega

/-- Closing moves every lamport, provided the global lamport bound holds. -/
theorem close_conserves (source destination : U64)
    (hfits : source.toNat + destination.toNat < 2 ^ 64) :
    (destination + source).toNat = source.toNat + destination.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Demonstrates why a proof over arbitrary individually valid accounts is
false: a destination can wrap if the global supply condition is omitted. -/
theorem transfer_without_supply_invariant_loses :
    (((1 : U64) - 1).toNat + ((0xffffffffffffffff : U64) + 1).toNat) ≠
      (1 : U64).toNat + (0xffffffffffffffff : U64).toNat := by decide

end Svm.Examples.PToken
