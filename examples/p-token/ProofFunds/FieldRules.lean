import ProofFunds.InstructionEffect

/-! The only bytes the six successful handlers can change. All intervals are
relative to physical records, so the same assertion covers aliased arguments. -/
namespace Svm.Examples.PToken.Any
open Svm.Abi Svm.Examples.Elf.PToken

def Separate (p n q w : Nat) := q + w ≤ p ∨ p + n ≤ q

namespace FundsInstruction

/-- A read disjoint from each field the instruction can modify. -/
def away (op : FundsInstruction) (b : ByteArray) (q w : Nat) : Prop :=
  let field (i off n : Nat) := Separate (account b i + off) n q w
  match op with
  | .mintTo | .mintToChecked => field 0 124 8 ∧ field 1 152 8
  | .burn | .burnChecked => field 0 152 8 ∧ field 1 124 8 ∧ field 0 160 4 ∧ field 0 209 8
  | .transfer => field 0 152 8 ∧ field 1 152 8 ∧ field 0 72 8 ∧ field 1 72 8 ∧ field 0 160 4 ∧ field 0 209 8
  | .transferChecked => field 0 152 8 ∧ field 2 152 8 ∧ field 0 72 8 ∧ field 2 72 8 ∧ field 0 160 4 ∧ field 0 209 8

def Frame (op : FundsInstruction) (b out : ByteArray) :=
  ∀ q w, op.away b q w → fieldAt out q w = fieldAt b q w

end FundsInstruction

namespace FundsInstruction

/-- Greatest account index that can contain a modified field. -/
def lastEndpoint : FundsInstruction → Nat
  | .transferChecked => 2
  | _ => 1

/-- Mint and burn write data only. Transfers also write data only when the
source's wrapped-SOL flag is clear. -/
def dataOnly (op : FundsInstruction) (b : ByteArray) : Prop :=
  match op with
  | .transfer | .transferChecked => u8At b (account b 0 + 197) = 0
  | _ => True

/-- Disjointness from both amount words and the source delegate fields. -/
def transferDataAway (b : ByteArray) (dest q w : Nat) : Prop :=
  Separate (account b 0 + 152) 8 q w ∧ Separate (account b dest + 152) 8 q w ∧
  Separate (account b 0 + 160) 4 q w ∧ Separate (account b 0 + 209) 8 q w

def TransferDataFrame (b out : ByteArray) (dest : Nat) :=
  u8At b (account b 0 + 197) = 0 → ∀ q w, transferDataAway b dest q w → fieldAt out q w = fieldAt b q w

/-- For the same physical record, compare positions within the header and data.
For distinct records the ABI layout proves separation, regardless of argument order. -/
private theorem separate_fields {b : ByteArray} (well : WellFormed b) {i j p n q w : Nat}
    (left : i < numAccounts b) (right : j < numAccounts b)
    (pFits : p+n ≤ recordSize b (account b i)) (qFits : q+w ≤ recordSize b (account b j))
    (within : account b i = account b j → Separate p n q w) :
    Separate (account b i + p) n (account b j + q) w := by
  rcases well.account_disjoint left right with eq | before | after
  · have := within eq
    unfold Separate at *; omega
  · unfold Separate; omega
  · unfold Separate; omega

private theorem internal {b : ByteArray} (well : WellFormed b) {i j p n q w : Nat}
    (hi : i < numAccounts b) (hj : j < numAccounts b) (pFits : p+n ≤ 10336) (qFits : q+w ≤ 10336)
    (within : Separate p n q w) : Separate (account b i+p) n (account b j+q) w := by
  have floor (k : Nat) : 10336 ≤ recordSize b (account b k) :=
    Nat.le_trans (Nat.le_add_left _ _) (accountSize_ge _)
  exact separate_fields well hi hj (Nat.le_trans pFits (floor _)) (Nat.le_trans qFits (floor _)) (fun _ => within)

/-- Writing any destination amount cannot set the source's native flag, even
when both positions refer to the same allocation. The first record starts at 8. -/
theorem nativeFlag_gap {b : ByteArray} (well : WellFormed b) {dest : Nat} (present : dest < numAccounts b) :
    206 ≤ account b dest + 152 ∨ account b dest + 152 + 8 ≤ 205 := by
  have first : 0 < numAccounts b := by omega
  have h := internal well present first (p := 152) (q := 197) (n := 8) (w := 1)
    (by decide) (by decide) (Or.inr (by decide))
  rw [well.account_zero first] at h
  exact h

/-- A program-proved data-only transfer frame fixes every record's lamports. -/
theorem transfer_lamports {b out : ByteArray} {dest j : Nat} (well : WellFormed b)
    (endpoints : dest < numAccounts b) (valid : j < numAccounts b) (f : TransferDataFrame b out dest)
    (plain : u8At b (account b 0 + 197) = 0) : u64At out (account b j+72) = u64At b (account b j+72) := by
  apply f plain
  unfold transferDataAway
  repeat' apply And.intro
  all_goals apply internal well (by omega) valid (by decide) (by decide)
  all_goals unfold Separate; omega

theorem Frame.mint_burn_lamports {op : FundsInstruction} {b out : ByteArray} (f : op.Frame b out)
    (ordinary : op ≠ .transfer ∧ op ≠ .transferChecked)
    (well : WellFormed b) (endpoints : op.lastEndpoint < numAccounts b) {j : Nat} (valid : j < numAccounts b) :
    u64At out (account b j+72) = u64At b (account b j+72) := by
  obtain ⟨notTransfer, notChecked⟩ := ordinary
  apply f
  cases op <;> simp only [away, lastEndpoint] at *
  all_goals first | exact (notTransfer rfl).elim | exact (notChecked rfl).elim | skip
  all_goals repeat' apply And.intro
  all_goals apply internal well (by omega) valid (by decide) (by decide)
  all_goals unfold Separate; omega

/-- All six instructions preserve every account's owner and data-length word. -/
theorem Frame.header {op : FundsInstruction} {b out : ByteArray} (f : op.Frame b out)
    (well : WellFormed b) (endpoints : op.lastEndpoint < numAccounts b)
    {j : Nat} (pos : j < numAccounts b) {q w : Nat}
    (read : (40 ≤ q ∧ q+w ≤ 72) ∨ (80 ≤ q ∧ q+w ≤ 88)) :
    fieldAt out (account b j+q) w = fieldAt b (account b j+q) w := by
  apply f
  cases op <;> simp only [away, lastEndpoint] at *
  all_goals repeat' apply And.intro
  all_goals apply internal well (by omega) pos (by decide) (by omega)
  all_goals unfold Separate; omega

/-- Each byte of a nonparticipant's record survives, including its header,
data, padding and growth reservation. Duplicates of a participant count as
that participant. -/
theorem Frame.other {op : FundsInstruction} {b out : ByteArray} (f : op.Frame b out)
    (well : WellFormed b) (endpoints : op.lastEndpoint < numAccounts b)
    {j : Nat} (pos : j < numAccounts b)
    (first : account b 0 ≠ account b j) (last : account b op.lastEndpoint ≠ account b j)
    {q w : Nat} (read : q+w ≤ recordSize b (account b j)) :
    fieldAt out (account b j+q) w = fieldAt b (account b j+q) w := by
  have disjoint {i p n : Nat} (hi : i < numAccounts b) (distinct : account b i ≠ account b j)
      (fits : p+n ≤ 10336) : Separate (account b i+p) n (account b j+q) w := by
    have room := accountSize_ge (dataLen b (account b i)).toNat
    apply separate_fields well hi pos _ read (fun eq => (distinct eq).elim)
    unfold recordSize; omega
  apply f
  cases op <;> simp only [away, lastEndpoint] at *
  all_goals repeat' apply And.intro
  all_goals apply disjoint (by omega) (by assumption) (by decide)

end FundsInstruction
end Svm.Examples.PToken.Any
