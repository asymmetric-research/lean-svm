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

/-- The block's footer, if it has one (Firedancer `apply_footer`).  An error
names a modelling gap; `none` is a footer the bank cannot apply. -/
def SlotBank.applyFooter (b : SlotBank) : Option Footer → Except Gap (Option SlotBank)
  | none => .ok (some b)
  | some f => Alpenglow.apply b f

/-- Process one block. An invalid transaction list has no bank or hash.
A footer the model does not define reports a gap before finalization. -/
def executeBlock (b : SlotBank) (blk : Block) : BlockResult BlockOutcome := do
  let b ← b.prepareBlock
  let (b, results) ← executeBlockTxns b blk.txns
  match b.applyFooter blk.footer with
  | .error g => throw (.gap g)
  | .ok none => throw (.failed .footer)
  | .ok (some b) =>
    let some (b, bankHash) := b.finalize blk.blockhash | throw (.failed .finalize)
    return { bank := b, bankHash, results }

/-- The bank of a later slot, built on a finished bank:
it sees the finished bank's accounts as its parent state and starts with
empty per-slot counters (Firedancer `fd_banks_clone_from_parent`). -/
def SlotBank.child (b : SlotBank) (bankHash : ByteArray) (slot : Nat) : SlotBank :=
  { b with slot, parentSlot := b.slot, parentAccount := b.account
           epochInputs.height := b.epochInputs.height.map (·+1)
           parentBankHash := bankHash, parentSignatureCount := b.signatureCount
           signatureCount := 0, executionFees := 0, priorityFees := 0
           cost := {} }

/-- Process a chain of blocks, given with their slots, each on the bank the
previous one left.  `b` is the finished bank the first block builds on and
`bankHash` its bank hash. An invalid block propagates its error. A modelling
gap ends the chain. Epoch snapshots and pending payouts are inherited. -/
def executeBlocks (b : SlotBank) (bankHash : ByteArray) :
    List (Nat × Block) → BlockResult (List BlockOutcome)
  | [] => .ok []
  | (slot, blk) :: rest => do
    let c := b.child bankHash slot
    let o ← executeBlock c blk
    let os ← executeBlocks o.bank o.bankHash rest
    return o :: os

end Svm
