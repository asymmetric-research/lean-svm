import Std.Data.HashMap
import Svm.Harness.TxnTest

/-!
# `block` fixtures

Executes one block the way Firedancer's harness does
(`fd_solfuzz_pb_block_run`, `src/flamenco/runtime/tests/fd_block_harness.c`)
and compares the bank hash and the capitalization.

Compared: the bank hash, the capitalization, the block cost and the leader
schedule.  Not compared yet: the stake delegations.  Fixtures that need something the block model lacks (a new
epoch, partitioned rewards in progress, a fee reward without a known
leader) are skipped as unmodelled.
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
  epochSchedule : ByteArray
  /-- What the probe reported, transaction by transaction. -/
  trace : Array String := #[]

/-- A cheap fingerprint of account data: its size and a few of its bytes. -/
def fingerprint (d : ByteArray) : UInt64 :=
  let byte (i : Nat) : UInt64 := (d.get! i).toUInt64
  let n := d.size
  if n < 64 then n.toUInt64 else
    [n / 2, n / 3, n / 5, n - 1, n - 9, 60, n / 7].foldl (fun h i => h * 1099511628211 + byte i) n.toUInt64

/-- Equality of byte arrays, immediate when they are the same object. -/
def sameBytes (a b : ByteArray) : Bool :=
  withPtrEq a b (fun _ => decide (a = b)) (by simp)

/-- Programs waiting to be loaded, by fingerprint of their account data. -/
abbrev ProgramCache := Std.HashMap UInt64 (List (Account × Thunk (Option ReadyProgram)))

/-- Add one entry per program account among `accts`; nothing is loaded yet. -/
def ProgramCache.add (cache : ProgramCache) (features : FeatureSet) (accts : Array Account) : ProgramCache :=
  let loaders := [Pubkey.bpfLoaderUpgradeable, Pubkey.bpfLoader, Pubkey.bpfLoaderDeprecated]
  accts.foldl (init := cache) fun t a =>
    if loaders.contains a.owner && a.data.size ≥ 64 then
      let k := fingerprint a.data
      t.insert k ((a, Thunk.mk fun _ => readyProgram features a) :: (t.getD k []))
    else t

/-- `readyProgram features`, loading each program of the cache at most once,
when first asked for.  An account is recognized by its owner and its bytes,
so the result is that of `readyProgram features` whatever account is passed.
The cache must be built beforehand and passed in: a table built inside this
function would be rebuilt on every call. -/
def ProgramCache.load (cache : ProgramCache) (features : FeatureSet) (a : Account) : Option ReadyProgram :=
  match (cache.getD (fingerprint a.data) []).find? fun (c, _) => c.owner = a.owner && sameBytes c.data a.data with
  | some (_, l) => l.get
  | none => readyProgram features a

/-- Account states that transactions of the block have set (`none`: the
account ceased to exist). -/
abbrev Overrides := Std.HashMap ByteArray (Option Account)

/-- `SlotBank.put` wraps the bank's account function in one more closure per
write, so lookups get slower as a block proceeds.  After a transaction has
been committed, `rebase` records the state of every account the transaction
names and makes the bank read from that record, falling back to `base` (the
bank before the first transaction).  This is the same function: a commit
only changes accounts the transaction names (`commit_account` in
`Svm/Proof/Commit.lean`). -/
def rebase (base : Pubkey → Option Account) (over : Overrides) (b : SlotBank) (keys : Array Pubkey) :
    Overrides × SlotBank :=
  let over := keys.foldl (init := over) fun t k => t.insert k.bytes (b.account k)
  (over, { b with account := fun k => (over[k.bytes]?).getD (base k) })

/-- A block context, parsed: the bank before the slot and the block. -/
structure Setup where
  bank : SlotBank
  txns : Array Txn
  /-- First signature of each transaction. -/
  sigs : Array ByteArray
  /-- The block hash. -/
  poh : ByteArray
  keys : Array Pubkey
  leaderStakes : Array VoteStake
  epochSchedule : ByteArray
  /-- The accounts the context supplies. -/
  accounts : Std.HashMap ByteArray Account := {}
  features : FeatureSet

/-- Execute a block context.  `ownParent`: the harness makes the bank its
own parent, so lookup tables are read as the previous transaction left
them; a real block reads them as of the end of the parent slot.  `footer`: the block footer, if the block has one. -/
def setupCtx (input : Pb.Msg) (ownParent : Bool := true) : Except String Setup := do
  let some bankm := input.sub 6 | throw "bad bank"
  let some fmsg := bankm.sub 16 | throw "bad features"
  let features ← parseFeatures fmsg
  if !features.meetsBaseline then
    throw s!"baseline: fixture disables {repr features.baselineViolations}, active on mainnet"
  let some acctMsgs := input.subs 2 | throw "bad accounts"
  let accts ← acctMsgs.mapM parseAcct
  let table : Std.HashMap ByteArray Account := accts.foldr (init := {}) fun a t =>
    if a.lamports = 0 then t.erase a.address.bytes else
      t.insert a.address.bytes { lamports := a.lamports, data := a.data.getD ByteArray.empty
                                 owner := a.owner, executable := a.executable }
  let store (k : Pubkey) : Option Account := table[k.bytes]?
  let some rent := (store Pubkey.sysvarRent).map (·.data) | throw "fixture lacks rent"
  let some epochSchedule := (store Pubkey.sysvarEpochSchedule).map (·.data)
    | throw "fixture lacks an epoch schedule"
  let some queue := bankm.subs 1 | throw "bad blockhash queue"
  let some frg := bankm.sub 3 | throw "bad fee rate governor"
  let some txms := input.subs 1 | throw "bad txns"
  let txns ← txms.mapM TxnTest.parseTxn
  -- The stakes of two epochs ago; only V4 vote states carry a collector
  -- and a block revenue commission.
  let some t2 := bankm.subs 18 | throw "bad epoch stakes"
  let leaderStakes ← t2.mapM fun v => do
    let some vote := Pubkey.ofBytes? (v.bytes 1) | throw "bad vote address"
    let some node := Pubkey.ofBytes? (v.bytes 2) | throw "bad node address"
    let v4 := v.nat 6 == 2
    let collector := if v4 then (Pubkey.ofBytes? (v.bytes 8)).getD node else node
    pure ({ vote, node, stake := v.nat 3, blockRevenueCollector := collector
            blockRevenueCommissionBps := if v4 then v.nat 9 % 65536 else 10000 } : VoteStake)
  let programs := ProgramCache.add {} features (table.fold (fun acc _ a => acc.push a) #[])
  let bank : SlotBank :=
    { features, slot := bankm.nat 4, parentSlot := bankm.nat 5
      account := store, parentAccount := store, rent, epochSchedule
      -- The fixture harness starts with 400 ms limits and the supplied
      -- genesis duration; feature reductions replace both when effective.
      slotParamsDefault := { nsPerSlot := loadLE (bankm.bytes 7) 0 16 }
      blockhashQueue := queue.map fun e => (e.bytes 1, e.nat 2)
      feeRateGovernor :=
        { targetLamportsPerSignature := frg.nat 1, targetSignaturesPerSlot := frg.nat 2
          minLamportsPerSignature := frg.nat 3, maxLamportsPerSignature := frg.nat 4
          burnPercent := frg.nat 5 }
      lamportsPerSignature := bankm.nat 2
      capitalization := bankm.nat 6
      lthash := bankm.bytes 12
      parentBankHash := bankm.bytes 11
      parentSignatureCount := bankm.nat 13
      leaderStakes
      programLoader := programs.load features
      -- A dumped block does not carry the hard forks; the last restart slot
      -- the parent stored stands in for them.
      hardForks := if ownParent then [] else
        ((store Pubkey.sysvarLastRestartSlot).filter (·.data.size = 8)).toList.map (loadLE ·.data 0 8) }
  if bank.lthash.size ≠ LtHash.size || bank.parentBankHash.size ≠ 32 then throw "bad parent hashes"
  if bank.slot = 0 then throw "unmodelled: genesis slot"
  if bank.epoch ≠ bank.parentEpoch then throw "unmodelled: new epoch"
  if EpochSchedule.epochOf epochSchedule (bank.slot + 1) ≠ bank.epoch then
    throw "unmodelled: feature activation before a new epoch"
  if ((store Pubkey.sysvarEpochRewards).map fun a => a.data.size ≥ 81 && a.data.get! 80 == 1) == some true then
    throw "unmodelled: partitioned epoch rewards"
  return { bank, txns, sigs := txms.map fun m => m.bytes 4, poh := bankm.bytes 10
           keys := accts.map (·.address), leaderStakes, epochSchedule, accounts := table, features }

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

/-- Execute the block of `setup` on `bank` (the bank of `setup`, or one that
continues an earlier block) step by step, with checks between the
transactions.  The block fixtures need it (`ownParent`), and so does the
per-transaction `probe`; a dumped mainnet block runs through `runSpec`. -/
def runBank (setup : Setup) (bank : SlotBank) (out : Pb.Msg) (ownParent : Bool := true)
    (footer : Option Footer := none)
    (probe : Nat → ByteArray → SlotBank → Array String := fun _ _ _ => #[]) :
    Except (String ⊕ BlockError) Run := do
  let { txns, sigs, poh, keys, leaderStakes, epochSchedule, .. } := setup
  -- The harness makes the bank its own parent, so lookup tables are read as
  -- the previous transaction left them, not as of the end of the parent
  -- slot.  The block is therefore run step by step here
  -- (`executeBlock` composes the same steps with a fixed parent state).
  let some prepared := bank.prepare
    | throw (.inr .prepare)
  let base := prepared.account
  let (b, results, trace, _) ← (txns.zipIdx).foldlM
      (init := (prepared, (#[] : Array TxnOutcome), (#[] : Array String), ({} : Overrides)))
      fun (b, rs, tr, over) (tx, i) => do
    let tr := tr ++ probe i (sigs.getD i ByteArray.empty) b
    let r := executeTxn (if ownParent then { b.toBank with parentAccount := b.account } else b.toBank) tx
    let tr := tr ++ outcomeTrace i r
    let bPrev := b
    if let some gap := r.unmodelled then throw (.inl s!"unmodelled: {gap}")
    let next ← (b.commit tx r).mapError Sum.inr
    let (over, b) := rebase base over next r.keys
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
  let b ← match footer with
    | none => pure b
    | some f => match Alpenglow.apply b f with
      | .error gap => throw (.inl s!"unmodelled: {gap}")
      | .ok none => throw (.inr .footer)
      | .ok (some b) => pure b
  let some (b, bankHash) := b.finalize poh
    | throw (.inr .finalize)
  return { out, o := { bank := b, bankHash, results := results.toList }
           keys, leaderStakes, epochSchedule, trace }

def blockError : BlockError → String
  | .rejected => "invalid block: rejected transaction"
  | .costLimit => "invalid block: transaction exceeds slot cost limits"
  | .prepare => "unmodelled: block not executable (malformed sysvars)"
  | .footer => "unmodelled: block not executable (no clock for the footer)"
  | .finalize => "unmodelled: block not executable (malformed sysvars or fee reward without leader)"

/-- Execute the block of `setup` on `bank` with `executeBlock`, the function
the theorems are about.  `setup` must not make the bank its own parent
(`setupCtx` with `ownParent := false`, as for a dumped mainnet block).  Only
the checks `outcomeTrace` makes are run. -/
def runSpec (setup : Setup) (bank : SlotBank) (out : Pb.Msg) (footer : Option Footer := none) :
    Except String Run := do
  let blk : Block := { txns := setup.txns.toList, blockhash := setup.poh, footer }
  let o ← (executeBlock bank blk).mapError blockError
  if let some gap := o.unmodelled then throw s!"unmodelled: {gap}"
  let trace := o.results.toArray.zipIdx.foldl (fun tr (r, i) => tr ++ outcomeTrace i r) #[]
  return { out, o, keys := setup.keys, leaderStakes := setup.leaderStakes
           epochSchedule := setup.epochSchedule, trace }

def runCtx (input out : Pb.Msg) (ownParent : Bool := true) (footer : Option Footer := none)
    (probe : Nat → ByteArray → SlotBank → Array String := fun _ _ _ => #[]) :
    Except (String ⊕ BlockError) Run := do
  let setup ← (setupCtx input ownParent).mapError Sum.inl
  runBank setup setup.bank out ownParent footer probe

private def fixture (bytes : ByteArray) : Except String (Pb.Msg × Pb.Msg) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  if !fx.has 3 then throw "noeffects: fixture has no effects"
  let some out := fx.sub 3 | throw "bad output"
  return (input, out)

def run (bytes : ByteArray) : Except String Run := do
  let (input, out) ← fixture bytes
  (runCtx input out).mapError (Sum.elim id blockError)

def check (bytes : ByteArray) : Except String (Array String) := do
  let (input, out) ← fixture bytes
  let r ← match runCtx input out with
    | .ok r => pure (some r)
    | .error (.inr .rejected) | .error (.inr .costLimit) => pure none
    | .error e => throw (e.elim id blockError)
  let some { o, leaderStakes, epochSchedule, .. } := r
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
  -- The leader schedule of the bank's epoch, as the harness summarizes it:
  -- the distinct leaders in address order, and each rotation's leader as
  -- an index into them.
  if let some ls := out.sub 5 then
    let epoch := o.bank.epoch
    let slotCnt := EpochSchedule.slotsIn epochSchedule epoch
    let some ds := Leaders.draws leaderStakes epoch ((slotCnt + 3) / 4)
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
  let result := executeBlocks { r.o.bank with processed := [] } r.o.bankHash [(bankm.nat 4, blk)]
  let os? ← match result with
    | .error .rejected | .error .costLimit => pure none
    | .error e => throw (blockError e)
    | .ok os => pure (some os)
  let some os := os? | return if out.bool 1 then #[] else #["model rejected a block expected to succeed"]
  let some o := os.head? | throw "no outcome"
  if let some gap := o.unmodelled then throw s!"unmodelled: {gap}"
  if EpochSchedule.epochOf r.epochSchedule (bankm.nat 4 + 1) ≠ o.bank.epoch then
    throw "unmodelled: feature activation before a new epoch"
  let mut errs : Array String := #[]
  if out.bool 1 then return #["model accepted a block expected to fail"]
  if o.bank.capitalization ≠ out.nat 2 then
    errs := errs.push s!"capitalization {o.bank.capitalization}, expected {out.nat 2}"
  if o.bankHash ≠ out.bytes 3 then
    errs := errs.push s!"bank hash {hex o.bankHash}, expected {hex (out.bytes 3)}"
  return errs

end Svm.Harness.BlockTest
