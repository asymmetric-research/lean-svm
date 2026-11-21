import Svm.Harness.BlockCapture

/-!
# `block` fixtures

Executes one block the way Firedancer's harness does
(`fd_solfuzz_pb_block_run`, `src/flamenco/runtime/tests/fd_block_harness.c`)
and compares the bank hash and the capitalization.

Compared: the bank hash, capitalization, block cost, leader schedule and
post-state of the reported stake delegations.
-/

namespace Svm.Harness.BlockTest

def hex (b : ByteArray) : String :=
  b.foldl (fun s x => s ++ String.singleton (Nat.digitChar (x.toNat / 16))
    ++ String.singleton (Nat.digitChar (x.toNat % 16))) ""

/-- A block fixture after running the model on it. -/
structure Run where
  /-- The expected effects. -/
  out : Pb.Msg
  o : BlockOutcome
  /-- Addresses of the fixture's accounts. -/
  keys : Array Pubkey
  leaderStakes : Array VoteStake
  epochSchedule : EpochSchedule
  /-- What the probe reported, transaction by transaction. -/
  trace : Array String := #[]

/-- What can be checked of one transaction from its outcome alone: that the
model included it, and the conditions `commit_conserves` assumes
(`Svm/Proof/Conservation.lean`). -/
def outcomeTrace (i : Nat) (r : TxnOutcome) : Array String := Id.run do
  if r.stage = .rejected then return #[s!"txn {i}: rejected by the model"]
  let mut tr := #[]
  if r.signatureFee + r.priorityFee > 2 ^ 64 - 1 then
    tr := tr.push s!"txn {i}: fee does not fit in 64 bits"
  if r.stage = .executed && r.error.isNone then
    if !r.writable.getD 0 false then
      tr := tr.push s!"txn {i}: succeeded with a fee payer that is not writable"
    if r.after.size ≠ r.keys.size then
      tr := tr.push s!"txn {i}: execution returned {r.after.size} accounts for {r.keys.size} keys"
  return tr

/-- Which accounts address lookup tables see during step-by-step execution. -/
inductive LookupTableView where
  | currentTransaction | parentSlot

def LookupTableView.txnBank (view : LookupTableView) (b : SlotBank) : Bank :=
  match view with
  | .currentTransaction => { b.toBank with parentAccount := b.account }
  | .parentSlot => b.toBank

/-- Execute step by step so fixture checks or a mainnet probe can inspect
each transaction. The address-lookup view does not select a bank constructor. -/
def runBank (setup : BlockSetup) (bank : SlotBank) (out : Pb.Msg) (view : LookupTableView)
    (footer : Option Footer := none)
    (probe : Nat → ByteArray → SlotBank → Array String := fun _ _ _ => #[]) :
    Except (String ⊕ Halt BlockError) Run := do
  let prepared ← bank.prepareBlock.mapError Sum.inr
  let programs := setup.programs.forFeatures prepared.features
  let base := prepared.account
  let (b, results, trace, _) ← setup.txns.zipIdx.foldlM
      (init := (prepared, (#[] : Array TxnOutcome), (#[] : Array String), Stored.empty))
      fun (b, rs, tr, over) (tx, i) => do
    let tr := tr ++ probe i (setup.sigs.getD i ByteArray.empty) b
    let r ← (Exec.executeTxn programs (view.txnBank b) tx).mapError (Sum.inr ∘ Halt.gap)
    let tr := tr ++ outcomeTrace i r
    let bPrev := b
    let next ← (b.commit tx r).mapError (Sum.inr ∘ Halt.failed)
    let (over, b) := over.rebase base next r.keys
    -- Lamports are conserved by every included transaction
    -- (`Svm/Proof/Conservation.lean`).
    let tr :=
      let held (x : SlotBank) : Nat := r.keys.foldl (fun s k => s + (x.get k).lamports) 0
      if held b + r.signatureFee + r.priorityFee ≠ held bPrev then
        tr.push s!"txn {i}: lamports not conserved ({held bPrev} before, {held b} after, fee {r.signatureFee + r.priorityFee})"
      else tr
    -- A durable nonce is spent by the transaction that uses it
    -- (`Svm/Proof/Nonce.lean` proves this for failed transactions only).
    let tr := match r.nonce.bind fun n => r.keys[n.index]? with
      | some key =>
        if ((storedNonce (b.get key)).map (·.2)) == some tx.recentBlockhash then
          tr.push s!"txn {i}: its durable nonce is still usable after the transaction"
        else tr
      | none => tr
    return (b, rs.push r, tr, over)
  let b ← (b.applyFooter footer).mapError Sum.inr
  let some (b, bankHash) := b.finalize setup.poh
    | throw (.inr (.failed .finalize))
  return { out, o := { bank := b, bankHash, results := results.toList }
           keys := setup.captured.keys, leaderStakes := setup.bank.leaderStakes
           epochSchedule := setup.bank.epochSchedule, trace }

def blockError : Halt BlockError → String
  | .gap g => s!"unmodelled: {g}"
  | .failed .rejected => "invalid block: rejected transaction"
  | .failed .costLimit => "invalid block: transaction exceeds slot cost limits"
  | .failed .prepare => "unmodelled: block not executable (malformed sysvars)"
  | .failed .invalidRewardCertificate => "invalid block: invalid footer reward certificate"
  | .failed .finalize => "unmodelled: block not executable (malformed sysvars or fee reward without leader)"

def fromOutcome (setup : BlockSetup) (out : Pb.Msg) (o : BlockOutcome) : Except String Run := do
  let trace := o.results.toArray.zipIdx.foldl (fun tr (r, i) => tr ++ outcomeTrace i r) #[]
  return { out, o, keys := setup.captured.keys, leaderStakes := setup.bank.leaderStakes
           epochSchedule := setup.bank.epochSchedule, trace }

/-- Execution-only replay from already parsed transactions. -/
def runSpec (setup : BlockSetup) (bank : SlotBank) (out : Pb.Msg) (footer : Option Footer := none) :
    Except String Run := do
  let blk : Block := { txns := setup.txns.toList, blockhash := setup.poh, footer }
  fromOutcome setup out (← (Exec.executeBlock setup.programs bank blk).mapError blockError)

private def runFixtureCtx (input out : Pb.Msg) : Except (String ⊕ Halt BlockError) Run := do
  let capture ← (BlockCapture.decode input).mapError Sum.inl
  let setup ← capture.fixtureSetup.mapError Sum.inl
  runBank setup setup.bank out .currentTransaction

private def fixture (bytes : ByteArray) : Except String (Pb.Msg × Pb.Msg) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  if !fx.has 3 then throw "noeffects: fixture has no effects"
  let some out := fx.sub 3 | throw "bad output"
  return (input, out)

def run (bytes : ByteArray) : Except String Run := do
  let (input, out) ← fixture bytes
  (runFixtureCtx input out).mapError (Sum.elim id blockError)

/-- `fd_block_harness.c` reports epochs from the `ushort` delegation cache,
expanding its all-ones sentinel to `ULONG_MAX`, rather than reporting the account bytes. -/
private def fixtureStakeEpoch (epoch : Nat) : Nat :=
  let cached := UInt16.ofNat epoch
  if cached == 0xffff then Epoch.u64Max else cached.toNat

def check (bytes : ByteArray) : Except String (Array String) := do
  let (input, out) ← fixture bytes
  let r ← match runFixtureCtx input out with
    | .ok r => pure (some r)
    | .error (.inr (.failed .rejected)) | .error (.inr (.failed .costLimit))
    | .error (.inr (.failed .invalidRewardCertificate)) => pure none
    | .error e => throw (e.elim id blockError)
  let some { o, epochSchedule, .. } := r
    | return if out.bool 1 then #[] else #["model rejected a block expected to succeed"]
  let mut errs : Array String := #[]
  if out.bool 1 then return #["model accepted a block expected to fail"]
  if o.bank.capitalization ≠ out.nat 2 then
    errs := errs.push s!"capitalization {o.bank.capitalization}, expected {out.nat 2}"
  if o.bankHash ≠ out.bytes 3 then
    errs := errs.push s!"bank hash {hex o.bankHash}, expected {hex (out.bytes 3)}"
  if let some ct := out.sub 4 then
    if o.bank.cost.blockCost ≠ ct.nat 1 then
      errs := errs.push s!"block cost {o.bank.cost.blockCost}, expected {ct.nat 1}"
  let some ds := out.subs 6 | throw "bad stake delegations"
  for row in ds do
    let some k := Pubkey.ofBytes? (row.bytes 1) | throw "bad stake delegation key"
    let some s := Epoch.delegation? k (o.bank.get k) | return errs.push s!"missing stake {hex k.bytes}"
    if s.vote.bytes != row.bytes 2 || s.amount != row.nat 3 ||
        fixtureStakeEpoch s.activation != row.nat 4 || fixtureStakeEpoch s.deactivation != row.nat 5 ||
        s.observed != row.nat 6 ||
        s.balance != row.nat 7 || s.size != row.nat 8 then
      errs := errs.push s!"stake delegation {hex k.bytes} differs"
  -- The leader schedule of the bank's epoch, as the harness summarizes it:
  -- the distinct leaders in address order, and each rotation's leader as
  -- an index into them.
  if let some ls := out.sub 5 then
    let epoch := o.bank.epoch
    let slotCnt := EpochSchedule.slotsIn epochSchedule epoch
    let some ds := Leaders.draws o.bank.leaderStakes epoch ((slotCnt + 3) / 4)
      | throw "unmodelled: no leader schedule"
    let nodes := ds.map (·.node)
    let uniq := ((nodes.toList.mergeSort fun a b => !Leaders.keyLt b a).eraseDups).toArray
    let le (n v : Nat) : ByteArray := storeLE (ByteArray.mk (Array.replicate n 0)) 0 v n
    let mapped := nodes.foldl (init := ByteArray.empty) fun acc k =>
      acc ++ le 4 ((uniq.findIdx? (· = k)).getD 0)
    let seed : UInt64 := 0xDEADFACE
    let h := le 8 (fdHash seed (uniq.foldl (fun acc k => acc ++ k.bytes) ByteArray.empty)).toNat
      ++ le 8 (fdHash seed mapped).toNat
    let got := (epoch, EpochSchedule.firstSlotOf epochSchedule epoch, slotCnt, uniq.size, slotCnt)
    let exp := (ls.nat 1, ls.nat 2, ls.nat 3, ls.nat 4, ls.nat 5)
    if got ≠ exp then errs := errs.push s!"leader schedule {got}, expected {exp}"
    if h ≠ ls.bytes 6 then errs := errs.push s!"leader schedule hash {hex h}, expected {hex (ls.bytes 6)}"
  return errs

/-- The state a block leaves, for building the next slot's fixture
(`tools/fd_oracle/gen_chain.py`): the accounts that exist among those the
fixture or its transactions name, then the bank's fields.  Little endian;
byte strings are length-prefixed. -/
def dump (bytes : ByteArray) : Except String ByteArray := do
  let r ← run bytes
  let b := r.o.bank
  let u64 (n : Nat) : ByteArray := storeLE (ByteArray.mk (Array.replicate 8 0)) 0 n 8
  let str (x : ByteArray) : ByteArray := u64 x.size ++ x
  let extra := #[Pubkey.sysvarClock, Pubkey.sysvarSlotHashes, Pubkey.sysvarSlotHistory,
    Pubkey.sysvarRecentBlockhashes, Pubkey.sysvarLastRestartSlot, Pubkey.incinerator]
    ++ r.leaderStakes.map (·.node) ++ r.leaderStakes.map (·.blockRevenueCollector)
    ++ r.leaderStakes.map (·.vote)
  let keys := (r.keys ++ extra ++ r.o.results.foldl (fun (acc : Array Pubkey) (x : TxnOutcome) => acc ++ x.keys) #[]).toList.eraseDups
  let live : List (Pubkey × Account) := keys.filterMap fun k => (b.account k).map (k, ·)
  let accts := live.foldl (init := u64 live.length) fun (acc : ByteArray) ((k, a) : Pubkey × Account) =>
    acc ++ k.bytes ++ u64 a.lamports ++ a.owner.bytes ++ ByteArray.mk #[if a.executable then 1 else 0]
      ++ str a.data
  let g := b.feeRateGovernor
  return accts ++ r.o.bankHash ++ b.lthash ++ u64 b.capitalization ++ u64 b.signatureCount
    ++ u64 b.lamportsPerSignature ++ u64 g.targetLamportsPerSignature ++ u64 g.targetSignaturesPerSlot
    ++ u64 g.minLamportsPerSignature ++ u64 g.maxLamportsPerSignature ++ u64 g.burnPercent
    ++ b.blockhashQueue.foldl (fun acc (h, lps) => acc ++ h ++ u64 lps) (u64 b.blockhashQueue.size)

/-- Two blocks in a row through `executeBlocks`: `first` is a block fixture
and `second` the fixture `gen_chain.py` built on the model's state after
it.  The second block is executed on the bank the first one left, without
going through the second fixture's accounts, and compared with what
Firedancer reported for it. -/
def checkChain (first second : ByteArray) : Except String (Array String) := do
  let r ← run first
  let some fx := Pb.decode second | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  let some out := fx.sub 3 | throw "noeffects: fixture has no effects"
  let some bankm := input.sub 6 | throw "bad bank"
  let some txms := input.subs 1 | throw "bad txns"
  let txns ← txms.mapM TxnTest.parseTxn
  let blk : Block := { txns := txns.toList, blockhash := bankm.bytes 10 }
  -- `gen_chain.py` dumps the accounts and the bank's fields but not the
  -- status cache, so Firedancer runs the second block with an empty one (and
  -- the generator reuses the first block's transactions in it).
  let cache := Exec.ProgramCache.build r.o.bank.features (r.keys.filterMap r.o.bank.account)
  let result := Exec.executeBlocks cache { r.o.bank with processed := [] } r.o.bankHash [(bankm.nat 4, blk)]
  let os? ← match result with
    | .error (.failed .rejected) | .error (.failed .costLimit)
    | .error (.failed .invalidRewardCertificate) => pure none
    | .error e => throw (blockError e)
    | .ok os => pure (some os)
  let some os := os? | return if out.bool 1 then #[] else #["model rejected a block expected to succeed"]
  let some o := os.head? | throw "no outcome"
  let mut errs : Array String := #[]
  if out.bool 1 then return #["model accepted a block expected to fail"]
  if o.bank.capitalization ≠ out.nat 2 then
    errs := errs.push s!"capitalization {o.bank.capitalization}, expected {out.nat 2}"
  if o.bankHash ≠ out.bytes 3 then
    errs := errs.push s!"bank hash {hex o.bankHash}, expected {hex (out.bytes 3)}"
  return errs

end Svm.Harness.BlockTest
