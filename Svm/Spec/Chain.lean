import Svm.Spec.BlockTxns
import Svm.Spec.Alpenglow

/-!
# Blocks and chains of blocks

A block runs on a bank prepared for its slot: its transactions in order,
its footer if it has one (`Alpenglow.apply`), then the slot's end
(`SlotBank.finalize`).  `executeBlocks` runs a chain of
blocks, each on a child of the bank the previous one left.
-/

namespace Svm

/-- A block: its transactions, its hash (the last PoH hash), and its
footer if it has one. -/
structure Block where
  txns : List Txn
  blockhash : ByteArray
  footer : Option Footer := none

structure BlockOutcome where
  bank : SlotBank
  bankHash : ByteArray
  results : List TxnOutcome
  /-- The first modelling gap reached, if any. -/
  unmodelled : Option String := none

/-- The block's footer, if it has one (Firedancer `apply_footer`).  An error
names a modelling gap; `none` is a footer the bank cannot apply. -/
def SlotBank.applyFooter (b : SlotBank) : Option Footer → Except String (Option SlotBank)
  | none => .ok (some b)
  | some f => Alpenglow.apply b f

/-- Process one block on a bank that was set up for its slot.  `none` if
the sysvar accounts are not in a state a bank can have or the footer
cannot be applied.  A footer the model does not define ends the block with
that gap, before the end of the slot (so without a bank hash). -/
def executeBlock (b : SlotBank) (blk : Block) : Option BlockOutcome := do
  let b ← b.prepare
  let (b, results) := executeBlockTxns b blk.txns
  let gap := results.findSome? (·.unmodelled)
  match b.applyFooter blk.footer with
  | .error footerGap => return { bank := b, bankHash := .empty, results, unmodelled := gap <|> some footerGap }
  | .ok none => none
  | .ok (some b) =>
    let (b, bankHash) ← b.finalize blk.blockhash
    return { bank := b, bankHash, results, unmodelled := gap }

/-- A block is valid only if each of its transactions could be included
and fit in the block's cost limits. -/
def BlockOutcome.valid (o : BlockOutcome) : Bool :=
  o.results.all (·.stage != .rejected) && !o.bank.costExceeded

/-- The bank of a later slot of the same epoch, built on a finished bank:
it sees the finished bank's accounts as its parent state and starts with
empty per-slot counters (Firedancer `fd_banks_clone_from_parent`). -/
def SlotBank.child (b : SlotBank) (bankHash : ByteArray) (slot : Nat) : SlotBank :=
  { b with slot, parentSlot := b.slot, parentAccount := b.account
           parentBankHash := bankHash, parentSignatureCount := b.signatureCount
           signatureCount := 0, executionFees := 0, priorityFees := 0
           cost := {}, costExceeded := false }

/-- Process a chain of blocks, given with their slots, each on the bank the
previous one left.  `b` is the finished bank the first block builds on and
`bankHash` its bank hash.  Stops with `none` at a block that cannot be
executed; an invalid block or a modelling gap is reported in its outcome
and ends the chain.  Slots that start a new epoch are a modelling gap. -/
def executeBlocks (b : SlotBank) (bankHash : ByteArray) :
    List (Nat × Block) → Option (List BlockOutcome)
  | [] => some []
  | (slot, blk) :: rest => do
    let c := b.child bankHash slot
    if c.epoch ≠ c.parentEpoch then
      return [{ bank := c, bankHash, results := [], unmodelled := some "new epoch" }]
    let o ← executeBlock c blk
    if !o.valid || o.unmodelled.isSome then return [o]
    let os ← executeBlocks o.bank o.bankHash rest
    return o :: os

end Svm
