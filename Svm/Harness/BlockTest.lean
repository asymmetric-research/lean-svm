import Std.Data.HashMap
import Svm.Harness.TxnTest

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
  epochSchedule : ByteArray
  /-- What the probe reported, transaction by transaction. -/
  trace : Array String := #[]

/-- A block context, parsed: the bank before the slot and the block. -/
structure Setup where
  bank : SlotBank
  programs : Exec.ProgramCache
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

/-- `BlockBank.vote_accounts_t_1` supplies the syscall's total and per-vote
stakes. An empty repeated field is an empty snapshot in the block fixture format. -/
def readEpochStakes (bank : Pb.Msg) : Except String EpochStakes := do
  let some rows := bank.subs 17 | throw "bad T-1 epoch stakes"
  let mut total : UInt64 := 0
  let mut stakes : Std.HashMap ByteArray Nat := {}
  for row in rows do
    let some vote := Pubkey.ofBytes? (row.bytes 1) | throw "bad T-1 vote address"
    let stake := row.nat 3
    total := total + UInt64.ofNat stake
    if stake != 0 then stakes := stakes.insert vote.bytes stake
  return .known total.toNat (some fun k => stakes.getD k.bytes 0)

/-- Execute a block context.  `ownParent`: the harness makes the bank its
own parent, so lookup tables are read as the previous transaction left
them; a real block reads them as of the end of the parent slot.  `footer`: the block footer, if the block has one.
`readTxns` runs after the bank, feature and account checks on the same
transaction messages the signatures in `sigs` come from; its extra result
(e.g. the authenticated packets) is returned with the setup. -/
def setupCtxWith {α : Type} (input : Pb.Msg) (ownParent : Bool)
    (readTxns : Array Pb.Msg → Except String (Array Txn × α)) :
    Except String (Setup × α) := do
  let some bankm := input.sub 6 | throw "bad bank"
  let some fmsg := bankm.sub 16 | throw "bad features"
  let complete := input.nat 100 == 1
  let features ← if complete then do
      let slots := input.fixed64s 102
      if slots.size != Feature.all.size || !input.has 103 || !input.has 104 then throw "incomplete epoch capture header"
      let atSlot := fun (g : Feature) => slots.getD g.ctorIdx Epoch.u64Max
      pure ({active := fun g => atSlot g ≤ bankm.nat 4, activationSlot := atSlot} : FeatureSet)
    else parseFeatures fmsg
  if !features.meetsBaseline then
    throw s!"baseline: fixture disables {repr features.baselineViolations}, active on mainnet"
  let some acctMsgs := input.subs 2 | throw "bad accounts"
  let accts ← acctMsgs.mapM parseAcct
  let table : Std.HashMap ByteArray Account := accts.foldr (init := {}) fun a t =>
    if a.lamports = 0 then t.erase a.address.bytes else
      t.insert a.address.bytes { lamports := a.lamports, data := a.data.getD ByteArray.empty
                                 owner := a.owner, executable := a.executable }
  let explicit := accts.foldl (fun (s : Std.HashSet ByteArray) a => s.insert a.address.bytes) {}
  let table := if !ownParent || complete then table else Id.run do
    let mut t := table
    for f in Feature.all do
      if features.active f && !explicit.contains f.address.bytes then
        t := t.insert f.address.bytes {owner := Pubkey.featureProgram, executable := false, lamports := 100000000, data := (ByteArray.mk #[1]) ++ SlotBank.zeros 8}
    return t
  let store (k : Pubkey) : Option Account := table[k.bytes]?
  let some rent := (store Pubkey.sysvarRent).map (·.data) | throw "fixture lacks rent"
  let some epochSchedule := (store Pubkey.sysvarEpochSchedule).map (·.data)
    | throw "fixture lacks an epoch schedule"
  let some queue := bankm.subs 1 | throw "bad blockhash queue"
  let some frg := bankm.sub 3 | throw "bad fee rate governor"
  let some txms := input.subs 1 | throw "bad txns"
  let epochStakes ← readEpochStakes bankm
  -- The stakes of two epochs ago; only V4 vote states carry a collector
  -- and a block revenue commission.
  let readSnapshot (field : Nat) : Except String (Array Epoch.Validator) := do
   let some rows := bankm.subs field | throw "bad epoch stakes"
   rows.mapM fun v => do
    let some vote := Pubkey.ofBytes? (v.bytes 1) | throw "bad vote address"
    let some node := Pubkey.ofBytes? (v.bytes 2) | throw "bad node address"
    let v4 := v.nat 6 == 2
    let collector := if v4 then (Pubkey.ofBytes? (v.bytes 8)).getD node else node
    let some cs := v.subs 5 | throw "bad epoch credits"
    pure { vote, node, stake := v.nat 3, blockRevenueCollector := collector
           blockRevenueCommissionBps := if v4 then v.nat 9 % 65536 else 10000
           commission := if v4 then v.nat 4 % 65536 else (v.nat 4 / 100 % 256)*100
           pending := if v4 then v.nat 10 else 0
           collector := if v4 then (Pubkey.ofBytes? (v.bytes 7)).getD vote else vote
           credits := (cs.filter fun m => !(m.nat 1 == Epoch.u64Max && m.nat 2 == Epoch.u64Max &&
               m.nat 3 == Epoch.u64Max)).map fun m => ⟨m.nat 1,m.nat 2,m.nat 3⟩ }
  let t1 ← readSnapshot 17
  let t2 ← readSnapshot 18
  -- Capture extension: the snapshot's historical BLS keys and older sets
  -- cannot be recovered from the current vote account bytes.
  let mut sets : Array (Array Epoch.Validator) := Array.replicate 5 #[]
  for row in input.bytesAll 101 do
    if row.size != 124 || row.get! 0 < 1 || row.get! 0 > 5 then throw "bad epoch vote record"
    let some vote := Pubkey.ofBytes? (row.extract 1 33) | throw "bad vote key"
    let some node := Pubkey.ofBytes? (row.extract 33 65) | throw "bad node key"
    let i := (row.get! 0).toNat-1
    let stake := loadLE row 65 8
    let commission := loadLE row 121 2
    let base ← if i < 2 then do
        let some v := (if i == 0 then t1 else t2).find? (·.vote == vote) | throw "epoch vote missing from context"
        if v.node != node || v.stake != stake || v.commission != commission then throw "epoch vote snapshot differs"
        pure v
      else pure {vote,node,stake,commission,collector := vote,blockRevenueCollector := node,pending := 0,credits := #[]}
    sets := sets.modify i (·.push {base with blsPubkey := if row.get! 123 == 1 then some (row.extract 73 121) else none})
  if complete && (sets[0]!.size != t1.size || sets[1]!.size != t2.size) then throw "incomplete epoch vote snapshots"
  let t1 := if complete then sets[0]! else t1
  let t2 := if complete then sets[1]! else t2
  let pEpoch := EpochSchedule.epochOf epochSchedule (bankm.nat 5)
  let prev := (List.range 3).filterMap fun i => if !complete || i+1 > pEpoch then none
    else some (pEpoch-(i+1),sets[i+2]!.map (·.toVoteStake))
  let leaderStakes := t2.map (·.toVoteStake)
  let some inflation := bankm.sub 8 | throw "bad inflation"
  let programs := Exec.ProgramCache.build features (table.fold (fun acc _ a => acc.push a) #[])
  let bank : SlotBank :=
    { features, slot := bankm.nat 4, parentSlot := bankm.nat 5
      account := store, parentAccount := store, rent, epochSchedule
      -- The fixture harness starts with 400 ms limits and the supplied
      -- genesis duration; feature reductions replace both when effective.
      slotParamsDefault := { nsPerSlot := if complete then input.nat 103 else loadLE (bankm.bytes 7) 0 16 }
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
      leaderStakes, epochStakes
      epochInputs := {
         height := some (bankm.nat 9), t1, t2, t3 := sets[2]!, previousLeaders := prev, featuresComplete := ownParent || complete
         genesisSlotsPerYear := if complete then some (Float.ofBits (UInt64.ofNat (input.nat 104))) else none
         stakeKeys := if ownParent || complete then some ((accts.filter (·.owner == Pubkey.stakeProgram)).map (·.address)) else none
         inflation := some ((Array.range 5).map fun i => Float.ofBits (UInt64.ofNat (inflation.nat (i+1)))) }
      -- A dumped block does not carry the hard forks; the last restart slot
      -- the parent stored stands in for them.
      hardForks := if ownParent then [] else
        ((store Pubkey.sysvarLastRestartSlot).filter (·.data.size = 8)).toList.map fun a => (loadLE a.data 0 8, 1) }
  if bank.lthash.size ≠ LtHash.size || bank.parentBankHash.size ≠ 32 then throw "bad parent hashes"
  let (txns, extra) ← readTxns txms
  return ({ bank, programs, txns, sigs := txms.map fun m => (m.bytesAll 4).getD 0 .empty, poh := bankm.bytes 10
            keys := accts.map (·.address), leaderStakes, epochSchedule, accounts := table, features }, extra)

/-- `setupCtxWith` for a reader that returns only the transactions. -/
def setupCtx (input : Pb.Msg) (ownParent : Bool := true)
    (readTxns : Array Pb.Msg → Except String (Array Txn) := (·.mapM TxnTest.parseTxn)) :
    Except String Setup :=
  (·.1) <$> setupCtxWith input ownParent fun ms => (·, ()) <$> readTxns ms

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
    Except (String ⊕ Halt BlockError) Run := do
  let { txns, sigs, poh, keys, leaderStakes, epochSchedule, .. } := setup
  -- The harness makes the bank its own parent, so lookup tables are read as
  -- the previous transaction left them, not as of the end of the parent
  -- slot.  The block is therefore run step by step here
  -- (`executeBlock` composes the same steps with a fixed parent state).
  let prepared ← bank.prepareBlock.mapError Sum.inr
  let programs := setup.programs.forFeatures prepared.features
  let base := prepared.account
  let (b, results, trace, _) ← (txns.zipIdx).foldlM
      (init := (prepared, (#[] : Array TxnOutcome), (#[] : Array String), Stored.empty))
      fun (b, rs, tr, over) (tx, i) => do
    let tr := tr ++ probe i (sigs.getD i ByteArray.empty) b
    let bank := if ownParent then { b.toBank with parentAccount := b.account } else b.toBank
    let r ← (Exec.executeTxn programs bank tx).mapError (Sum.inr ∘ Halt.gap)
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
  let some (b, bankHash) := b.finalize poh
    | throw (.inr (.failed .finalize))
  return { out, o := { bank := b, bankHash, results := results.toList }
           keys, leaderStakes, epochSchedule, trace }

def blockError : Halt BlockError → String
  | .gap g => s!"unmodelled: {g}"
  | .failed .rejected => "invalid block: rejected transaction"
  | .failed .costLimit => "invalid block: transaction exceeds slot cost limits"
  | .failed .prepare => "unmodelled: block not executable (malformed sysvars)"
  | .failed .invalidRewardCertificate => "invalid block: invalid footer reward certificate"
  | .failed .finalize => "unmodelled: block not executable (malformed sysvars or fee reward without leader)"

def fromOutcome (setup : Setup) (out : Pb.Msg) (o : BlockOutcome) : Except String Run := do
  let trace := o.results.toArray.zipIdx.foldl (fun tr (r, i) => tr ++ outcomeTrace i r) #[]
  return { out, o, keys := setup.keys, leaderStakes := setup.leaderStakes
           epochSchedule := setup.epochSchedule, trace }

/-- Execution-only replay from already parsed transactions. -/
def runSpec (setup : Setup) (bank : SlotBank) (out : Pb.Msg) (footer : Option Footer := none) :
    Except String Run := do
  let blk : Block := { txns := setup.txns.toList, blockhash := setup.poh, footer }
  fromOutcome setup out (← (Exec.executeBlock setup.programs bank blk).mapError blockError)

def runCtx (input out : Pb.Msg) (ownParent : Bool := true) (footer : Option Footer := none)
    (probe : Nat → ByteArray → SlotBank → Array String := fun _ _ _ => #[]) :
    Except (String ⊕ Halt BlockError) Run := do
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
    if s.vote.bytes != row.bytes 2 || s.amount != row.nat 3 || s.activation != row.nat 4 ||
        s.deactivation != row.nat 5 || s.observed != row.nat 6 ||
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
