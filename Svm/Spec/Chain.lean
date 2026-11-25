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

/-- A completed block: its transactions, its hash (the last PoH hash), and
its footer. Alpenglow requires a footer after the certified genesis slot. -/
structure Block where
  /-- Transactions in supplied ledger order. Under SIMD-0083, same-entry
  account conflicts are legal; `executeBlockTxns` applies the earlier
  transaction's writes before executing the later transaction.
  The flat list does not verify entry hashes or ticks. -/
  txns : List Txn
  blockhash : ByteArray
  footer : Option Footer := none

structure BlockOutcome where
  bank : SlotBank
  bankHash : ByteArray
  results : List TxnOutcome

/-- Agave `BlockComponentProcessor::on_final` requires a footer on every
Alpenglow block, including blocks with no certificates. The recorded
genesis slot distinguishes migration from feature activation. -/
def SlotBank.applyFooter (b : SlotBank) : Option Footer → BlockResult SlotBank
  | none =>
    if (Vote.migrationSlot b.account).any (· < b.slot) then .error (.failed .missingFooter)
    else .ok b
  | some f => Alpenglow.apply b f

/-- Process one block. An invalid transaction list has no bank or hash.
A footer the model does not define reports a gap before finalization. -/
def executeBlock (b : SlotBank) (blk : Block) : BlockResult BlockOutcome := do
  let b ← b.prepareBlock
  let (b, results) ← executeBlockTxns b blk.txns
  let b ← b.applyFooter blk.footer
  match b.finalize blk.blockhash with
  | none => throw (.failed .finalize)
  | some (bank, bankHash) => return { bank, bankHash, results }

/-- The bank of a later slot, built on a finished bank:
it sees the finished bank's accounts as its parent state and starts with
empty per-slot counters (Firedancer `fd_banks_clone_from_parent`). -/
def SlotBank.child (b : SlotBank) (bankHash : ByteArray) (slot : Nat) : SlotBank :=
  { b with slot, parentSlot := b.slot, parentStore := b.accounts, changes := ∅
           epochInputs.height := b.epochInputs.height.map (·+1)
           parentBankHash := bankHash, parentSignatureCount := b.signatureCount
           signatureCount := 0, executionFees := 0, priorityFees := 0
           cost := {} }

@[simp] theorem SlotBank.child_parentAccount (b : SlotBank) (hash : ByteArray) (slot : Nat) (k : Pubkey) :
    (b.child hash slot).parentAccount k = b.account k := b.lookup_accounts k

@[simp] theorem SlotBank.child_account (b : SlotBank) (hash : ByteArray) (slot : Nat) (k : Pubkey) :
    (b.child hash slot).account k = b.account k := by
  simpa only [SlotBank.account, SlotBank.child, AccountDelta.lookup, Std.ExtTreeMap.getElem?_empty]
    using b.lookup_accounts k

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
