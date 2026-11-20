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
  /-- Transactions in supplied ledger order. Under SIMD-0083, same-entry
  account conflicts are legal; `executeBlockTxns` preserves their order.
  The flat list does not verify entry hashes or ticks. -/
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

/-- Process one block. An invalid transaction list has no bank or hash.
A footer the model does not define reports a gap before finalization. -/
def executeBlock (b : SlotBank) (blk : Block) : Except BlockError BlockOutcome := do
  let some b := b.prepare | throw .prepare
  let (b, results) ← executeBlockTxns b blk.txns
  let gap := results.findSome? (·.unmodelled)
  match b.applyFooter blk.footer with
  | .error footerGap => return { bank := b, bankHash := .empty, results, unmodelled := gap <|> some footerGap }
  | .ok none => throw .footer
  | .ok (some b) =>
    let some (b, bankHash) := b.finalize blk.blockhash | throw .finalize
    return { bank := b, bankHash, results, unmodelled := gap }

/-- The bank of a later slot of the same epoch, built on a finished bank:
it sees the finished bank's accounts as its parent state and starts with
empty per-slot counters (Firedancer `fd_banks_clone_from_parent`). -/
def SlotBank.child (b : SlotBank) (bankHash : ByteArray) (slot : Nat) : SlotBank :=
  { b with slot, parentSlot := b.slot, parentAccount := b.account
           parentBankHash := bankHash, parentSignatureCount := b.signatureCount
           signatureCount := 0, executionFees := 0, priorityFees := 0
           cost := {} }

/-- Process a chain of blocks, given with their slots, each on the bank the
previous one left.  `b` is the finished bank the first block builds on and
`bankHash` its bank hash. An invalid block propagates its error. A modelling
gap ends the chain. Slots that start a new epoch are a modelling gap. -/
def executeBlocks (b : SlotBank) (bankHash : ByteArray) :
    List (Nat × Block) → Except BlockError (List BlockOutcome)
  | [] => .ok []
  | (slot, blk) :: rest => do
    let c := b.child bankHash slot
    if c.epoch ≠ c.parentEpoch then
      return [{ bank := c, bankHash, results := [], unmodelled := some "new epoch" }]
    let o ← executeBlock c blk
    if o.unmodelled.isSome then return [o]
    let os ← executeBlocks o.bank o.bankHash rest
    return o :: os

end Svm
