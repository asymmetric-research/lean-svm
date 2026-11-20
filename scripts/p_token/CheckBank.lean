import Svm.Examples.PToken.BatchCheck
import Svm.Harness.PToken

/-! Exercise the pinned ELF using real transaction admission, fees, the
instructions sysvar and bank commit. The recipient starts with zero tokens
and a frozen holder is outside the transaction. -/
open Svm Svm.Examples.PToken Svm.Harness.PToken

deriving instance DecidableEq for TxnError

private def makeBank (elf : ByteArray) : SlotBank := Id.run do
  let program : Account := { data := elf, lamports := 1, owner := Pubkey.bpfLoader, executable := true }
  let rows : Array (Pubkey × Account) := #[
    (tokenId, program), (key 4, {emptyAccount with lamports := 5_000_000}),
    (key 1, account (tokenData 10)), (key 2, account (tokenData 0 (key 6))),
    (key 3, account (mintData 15)), (key 5, account (tokenData 5 (key 6) (key 3) none true)),
    (Pubkey.sysvarRent, { data := rentData, lamports := 1, owner := Pubkey.sysvarOwner, executable := false })]
  let lookup := fun k => (rows.find? (·.1 == k)).map Prod.snd
  let initial : SlotBank :=
    { features := features 0, slot := 10, parentSlot := 9, account := fun _ => none, parentAccount := lookup
      rent := rentData, epochStakes := .unavailable, epochSchedule := zeros 33, blockhashQueue := #[(zeros 32, 5000)]
      feeRateGovernor := ⟨5000, 0, 5000, 5000, 50⟩, lamportsPerSignature := 5000
      capitalization := (rows.map (·.2.lamports)).sum, lthash := LtHash.zero
      parentBankHash := zeros 32, parentSignatureCount := 0 }
  return rows.foldl (fun bank (k, a) => bank.put k a) initial

private def transaction (amounts : Array Nat) (destination : Nat) : Txn :=
  { version := .legacy, numSignatures := 1, numReadonlySigned := 0, numReadonlyUnsigned := 2
    staticKeys := #[key 4, key 1, key 2, tokenId, Pubkey.sysvarInstructions], recentBlockhash := zeros 32
    instrs := amounts.map fun n => {programIdx := 3, accounts := #[1, destination, 0], data := amountIx 3 n} }

private def check (bank : SlotBank) (amounts : Array Nat) (error : Option TxnError)
    (debit : Nat) (vmUnits : Option Nat) (destination : Nat := 2) : IO Unit := do
  let tx := transaction amounts destination
  let outcome := executeTxn bank.toBank tx
  unless outcome.stage == .executed && decide (outcome.error = error) && outcome.unmodelled.isNone do
    throw (IO.userError s!"bank transfer {amounts}, stage {repr outcome.stage}, error {repr outcome.error}, gap {outcome.unmodelled}")
  if let some used := vmUnits then
    unless outcome.computeUnitsLeft + used == outcome.budget.unitLimit do
      throw (IO.userError s!"incorrect compute charge for {amounts}")
  let post ← IO.ofExcept ((bank.commit tx outcome).mapError reprStr)
  let tokens := post.programAccounts tokenId
  let old := bank.programAccounts tokenId
  unless accountEq (post.get (key 1)) (account (tokenData (10-debit))) &&
         accountEq (post.get (key 2)) (account (tokenData debit (key 6))) &&
         accountEq (post.get (key 5)) (bank.get (key 5)) &&
         accountEq (post.get (key 3)) (bank.get (key 3)) &&
         (post.get (key 4)).lamports + tx.signatureFee == (bank.get (key 4)).lamports do
    throw (IO.userError s!"incorrect committed account or fee for {amounts}")
  let holders := #[key 1, key 5]
  let next := AccountTable.insertKey (AccountTable.insertKey holders (key 1)) (key 2)
  unless Ledger.issued? tokens tokenId (key 3) == some 15 &&
         Ledger.circulating tokens tokenId (key 3) next == Ledger.circulating old tokenId (key 3) holders do
    throw (IO.userError s!"incorrect bank supply for {amounts}")

/-- The runtime loads each transaction from the bank left by the preceding
one, including across a failed transfer. -/
private def checkHistory (bank : SlotBank) : IO Unit := do
  let txs := [transaction #[4] 2, transaction #[1] 1, transaction #[8] 2, transaction #[2] 2]
  let (final, results) ← IO.ofExcept ((executeBlockTxns bank txs).mapError reprStr)
  let expected := [none, none, some (.instructionError 0 (.custom 1)), none]
  unless decide (results.map (·.error) = expected) && results.all (fun o => o.unmodelled.isNone) do
    throw (IO.userError s!"unexpected transaction sequence outcomes {repr (results.map (·.error))}")
  let tokens := final.programAccounts tokenId
  unless accountEq (final.get (key 1)) (account (tokenData 4)) &&
         accountEq (final.get (key 2)) (account (tokenData 6 (key 6))) &&
         accountEq (final.get (key 5)) (bank.get (key 5)) &&
         Ledger.issued? tokens tokenId (key 3) == some 15 &&
         Ledger.circulating tokens tokenId (key 3) #[key 1, key 2, key 5] == 15 do
    throw (IO.userError "incorrect balances or mint supply after the transaction sequence")

/-- The second owner spends from an initially empty account in the same
transaction. Later instructions reuse both endpoints, including a self-transfer. -/
private def checkBatch (bank : SlotBank) (lateFailure : Bool) : IO Unit := do
  let bank := (bank.put (key 7) (account (tokenData 0))).put (key 6) {emptyAccount with lamports := 5_000_000}
  let ix := fun (s d owner n : Nat) => ({programIdx := 5, accounts := #[s, d, owner], data := amountIx 3 n} : CompiledInstr)
  let orders := #[ix 2 3 0 6, ix 3 4 1 4, ix 4 4 0 1, ix 4 2 0 2, ix 3 4 1 0]
  let tx : Txn :=
    { version := .legacy, numSignatures := 2, numReadonlySigned := 1, numReadonlyUnsigned := 2
      staticKeys := #[key 4, key 6, key 1, key 2, key 7, tokenId, Pubkey.sysvarInstructions]
      recentBlockhash := zeros 32, instrs := if lateFailure then orders.push (ix 3 2 1 3) else orders }
  let tracked := fun m => if m = key 3 then some (15 : U64) else none
  let move := fun s d n => TransferOrder.transfer (key 3) (key s) (key d) n
  let expectedOrders := [move 1 2 6, move 2 7 4, .selfTransfer (key 7) 1, move 7 1 2, move 2 7 0]
  if lateFailure then
    if (checkTransferBatch bank tx tracked (expectedOrders ++ [move 2 1 3])).isSome then
      throw (IO.userError "certified an unfunded final order")
  else
    unless (checkTransferBatch bank tx tracked expectedOrders).isSome do
      throw (IO.userError "batch certificate failed for the two-owner transaction")
    if (checkTransferBatch bank tx tracked (expectedOrders.set 1 (move 2 1 4))).isSome ||
       (checkTransferBatch bank tx tracked (expectedOrders.set 3 (move 7 1 1))).isSome ||
       (checkTransferBatch bank tx (fun _ => none) expectedOrders).isSome ||
       (checkTransferBatch bank {tx with numSignatures := 1, numReadonlySigned := 0} tracked expectedOrders).isSome then
      throw (IO.userError "certified an incorrect recipient, amount, mint coverage or signer")
  let out := executeTxn bank.toBank tx
  let post ← IO.ofExcept ((bank.commit tx out).mapError reprStr)
  let expected := if lateFailure then some (.instructionError 5 (.custom 1)) else none
  unless out.unmodelled.isNone && decide (out.error = expected) do
    throw (IO.userError s!"unexpected batch outcome {repr out.error}")
  unless lateFailure || out.computeUnitsLeft + 447 == out.budget.unitLimit do
    throw (IO.userError "incorrect batch compute charge")
  let balances := if lateFailure then (10, 0, 0) else (6, 2, 2)
  unless accountEq (post.get (key 1)) (account (tokenData balances.1)) &&
         accountEq (post.get (key 2)) (account (tokenData balances.2.1 (key 6))) &&
         accountEq (post.get (key 7)) (account (tokenData balances.2.2)) &&
         accountEq (post.get (key 3)) (bank.get (key 3)) && accountEq (post.get (key 5)) (bank.get (key 5)) &&
         (post.get (key 4)).lamports + tx.signatureFee == (bank.get (key 4)).lamports &&
         Ledger.circulating (post.programAccounts tokenId) tokenId (key 3) #[key 1, key 2, key 7, key 5] == 15 do
    throw (IO.userError s!"incorrect token accounts or fee after batch, lateFailure={lateFailure}")

def main : IO Unit := do
  let bank := makeBank (← IO.FS.readBinFile "examples/p-token/spl_p_token-1.0.0.so")
  check bank #[4] none 4 (some 76)
  check bank #[0] none 0 (some 94)
  check bank #[4, 2] none 6 (some 152)
  check bank #[4, 7] (some (.instructionError 1 (.custom 1))) 0 none
  check bank #[4] none 0 (some 125) (destination := 1)
  check bank #[0] none 0 (some 124) (destination := 1)
  unless (checkTransferBatch bank (transaction #[0] 2) (fun _ => none) [.transfer (key 3) (key 1) (key 2) 0]).isSome do
    throw (IO.userError "zero transfer required a tracked mint")
  checkBatch bank false
  checkBatch bank true
  checkHistory bank
  let tx := transaction #[4] 2
  let .error .rejected := executeBlockTxns bank [tx, tx, transaction #[0] 2]
    | throw (IO.userError "a replay in the middle must invalidate the whole block")
  let full := { bank with cost := { blockCost := 2^64 } }
  let .error .costLimit := executeBlockTxns full [tx, tx]
    | throw (IO.userError "the first cost failure must take precedence over the suffix")
  IO.println "8 bank transfer regressions and a four-transaction execution sequence passed"
