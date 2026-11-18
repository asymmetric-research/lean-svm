import Svm.Examples.PToken.OwnerBank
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
      rent := rentData, epochSchedule := zeros 33, blockhashQueue := #[(zeros 32, 5000)]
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
  let post := bank.commit tx outcome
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
  let (final, results) := executeBlockTxns bank txs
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

def main : IO Unit := do
  let bank := makeBank (← IO.FS.readBinFile "examples/p-token/spl_p_token-1.0.0.so")
  check bank #[4] none 4 (some 76)
  check bank #[0] none 0 (some 94)
  check bank #[4, 2] none 6 (some 152)
  check bank #[4, 7] (some (.instructionError 1 (.custom 1))) 0 none
  check bank #[4] none 0 (some 125) (destination := 1)
  check bank #[0] none 0 (some 124) (destination := 1)
  checkHistory bank
  IO.println "6 bank transfer regressions and a four-transaction execution sequence passed"
