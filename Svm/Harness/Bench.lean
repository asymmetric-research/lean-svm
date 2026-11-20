import Svm.Harness.MainnetBlock

/-!
# Block benchmark

Executes one dumped mainnet block (see `MainnetBlock`) and reports where the
time goes: each phase of the block, and each transaction.  The output is one
JSON object on standard output; `tools/bench/bench.py` runs it repeatedly,
records the results and renders them.

The block is run the same way `MainnetBlock.check` runs it, and the bank
hash is compared, so that a benchmark of a model that has stopped being
correct says so.
-/

namespace Svm.Harness.Bench

def hexPrefix (b : ByteArray) (n : Nat := 8) : String := BlockTest.hex (b.extract 0 n)

/-- Evaluate `f ()` now and return the nanoseconds it took. -/
def timed (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let x ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (x, t1 - t0)

def stageName : TxnStage → String
  | .rejected => "rejected"
  | .noop => "noop"
  | .feesOnly => "fees_only"
  | .executed => "executed"

/-- The programs the instructions of a transaction name (first 8 bytes,
hex); `lookup` for one loaded from a lookup table. -/
def programs (tx : Txn) : List String :=
  (tx.instrs.toList.map fun i =>
    match tx.staticKeys[i.programIdx]? with
    | some k => hexPrefix k.bytes
    | none => "lookup").eraseDups

def jsonList (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"
def jsonStr (s : String) : String := "\"" ++ s ++ "\""

def run (ctx side wire : ByteArray) : IO String := do
  let (input?, decodeNs) ← timed fun _ => Pb.decode ctx
  let some input := input? | throw (IO.userError "undecodable block context")
  let (admitted, verifyNs) ← timed fun _ => do
    let some msgs := input.subs 1 | throw "bad transactions"
    SignedDump.admit wire msgs
  let txns ← IO.ofExcept admitted
  let (parsed, parseNs) ← timed fun _ =>
    (do
      let s ← MainnetBlock.replaySide side
      let setup ← MainnetBlock.withBls s (← BlockTest.setupCtx input false (fun _ => pure txns))
      pure (setup, s) : Except String (BlockTest.Setup × MainnetBlock.Side))
  let (setup, s) ← match parsed with
    | .ok x => pure x
    | .error e => throw (IO.userError e)
  let (prepared, prepareNs) ← timed fun _ => setup.bank.prepareBlock
  let prepared ← IO.ofExcept (prepared.mapError BlockTest.blockError)
  let mut b := prepared
  let base := prepared.account
  let mut over := Stored.empty
  let mut rows : Array String := #[]
  let mut execNs := 0
  let mut commitNs := 0
  for tx in setup.txns, sig in setup.sigs do
    let bank := b.toBank
    let (r, e) ← timed fun _ => Exec.executeTxn setup.programs bank tx
    let r ← IO.ofExcept (r.mapError fun g => BlockTest.blockError (.gap g))
    let b0 := b
    let over0 := over
    let (res, c) ← timed fun _ =>
      (b0.commit tx r).map fun next => over0.rebase base next r.keys
    let (over', b') ← IO.ofExcept (res.mapError (BlockTest.blockError ∘ Halt.failed))
    b := b'
    over := over'
    execNs := execNs + e
    commitNs := commitNs + c
    rows := rows.push <| "{" ++ ", ".intercalate
      [s!"\"i\": {rows.size}", s!"\"sig\": {jsonStr (hexPrefix sig)}",
       s!"\"exec_ns\": {e}", s!"\"commit_ns\": {c}",
       s!"\"stage\": {jsonStr (stageName r.stage)}", s!"\"ok\": {r.error.isNone}",
       s!"\"cu\": {r.budget.unitLimit - r.computeUnitsLeft}", s!"\"cu_limit\": {r.budget.unitLimit}",
       s!"\"accounts\": {r.keys.size}", s!"\"loaded_bytes\": {r.loadedAccountsDataSize}",
       s!"\"instrs\": {tx.instrs.size}",
       s!"\"programs\": {jsonList ((programs tx).map jsonStr)}"] ++ "}"
  let bTxns := b
  let (afterFooter, footerNs) ← timed fun _ =>
    bTxns.applyFooter s.footer
  let afterFooter ← IO.ofExcept (afterFooter.mapError fun g => BlockTest.blockError (.gap g))
  let some afterFooter := afterFooter | throw (IO.userError (BlockTest.blockError (.failed .footer)))
  let (fin, finalizeNs) ← timed fun _ => afterFooter.finalize setup.poh
  let some (_, bankHash) := fin | throw (IO.userError (BlockTest.blockError (.failed .finalize)))
  let parseNs := parseNs + decodeNs
  let total := parseNs + verifyNs + prepareNs + execNs + commitNs + footerNs + finalizeNs
  return "{" ++ ", ".intercalate
    [s!"\"slot\": {s.slot}", s!"\"bank_hash_ok\": {bankHash == s.bankHash}",
     s!"\"txns\": {setup.txns.size}", s!"\"total_ns\": {total}",
     "\"phases_ns\": {" ++ ", ".intercalate
       [s!"\"parse\": {parseNs}", s!"\"verify\": {verifyNs}", s!"\"prepare\": {prepareNs}", s!"\"execute\": {execNs}",
        s!"\"commit\": {commitNs}", s!"\"footer\": {footerNs}", s!"\"finalize\": {finalizeNs}"] ++ "}",
     "\"txn\": [\n  " ++ ",\n  ".intercalate rows.toList ++ "\n]"] ++ "}"

end Svm.Harness.Bench
