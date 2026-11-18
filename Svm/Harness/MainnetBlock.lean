import Svm.Harness.BlockTest

/-!
# Mainnet blocks

A block as Firedancer dumps it while replaying a ledger (`[capture]
dump_block_to_pb`): `block-<slot>.blockctx`, the block's transactions and
the accounts they can touch as of the parent slot, and
`block-<slot>.footer`, written by the patch in
`tools/fd_oracle/replay_dump.patch`: the bank hash and capitalization
Firedancer computed, the footer's inputs, and the accounts the footer wrote.

The model executes the block and must arrive at the same bank hash, which is
the one the cluster agreed on.
-/

namespace Svm.Harness.MainnetBlock

structure Side where
  slot : Nat
  bankHash : ByteArray
  lthash : ByteArray
  capitalization : Nat
  footer : Option Footer
  /-- What Firedancer derived from the footer; the model derives it itself
  and is compared with this. -/
  plan : Option FooterPlan := none
  /-- The validators of the epoch as Firedancer's stake snapshot has them:
  vote account, identity, stake, compressed BLS key and whether that key
  is valid. -/
  validators : Array (Pubkey × Pubkey × Nat × ByteArray × Bool) := #[]
  /-- Accounts the footer wrote, as Firedancer left them. -/
  post : Array (Pubkey × Account)

structure Rd where
  b : ByteArray
  pos : Nat := 0

def Rd.take (r : Rd) (n : Nat) : Except String (ByteArray × Rd) :=
  if r.pos + n ≤ r.b.size then pure (r.b.extract r.pos (r.pos + n), { r with pos := r.pos + n })
  else throw "truncated sidecar"
def Rd.nat (r : Rd) (n : Nat) : Except String (Nat × Rd) := do
  let (x, r) ← r.take n; pure (loadLE x 0 n, r)
def Rd.key (r : Rd) : Except String (Pubkey × Rd) := do
  let (x, r) ← r.take 32
  match Pubkey.ofBytes? x with
  | some k => pure (k, r)
  | none => throw "bad key"
def Rd.i64 (r : Rd) : Except String (Int × Rd) := do
  let (x, r) ← r.nat 8; pure (Alpenglow.toI64 x, r)

def Rd.many (item : Rd → Except String (α × Rd)) : Nat → Rd → Except String (Array α × Rd)
  | 0, r => pure (#[], r)
  | n + 1, r => do
    let (x, r) ← item r
    let (xs, r) ← Rd.many item n r
    pure (#[x] ++ xs, r)

/-- An account as the dump tools write it. -/
def Rd.acct (r : Rd) : Except String ((Pubkey × Account) × Rd) := do
  let (k, r) ← r.key
  let (lamports, r) ← r.nat 8
  let (owner, r) ← r.key
  let (ex, r) ← r.nat 1
  let (len, r) ← r.nat 8
  let (data, r) ← r.take len
  pure ((k, { lamports, data, owner, executable := ex ≠ 0 }), r)

/-- `block-<slot>.post`: accounts as Firedancer left them after the block. -/
partial def parsePost (bytes : ByteArray) : Except String (Array (Pubkey × Account)) := do
  let mut r : Rd := { b := bytes }
  let mut out := #[]
  while r.pos < bytes.size do
    let (x, r') ← r.acct
    out := out.push x
    r := r'
  return out

def parseSide (bytes : ByteArray) : Except String Side := do
  let r : Rd := { b := bytes }
  let (magic, r) ← r.take 8
  if magic ≠ "FDFOOT01".toUTF8 then throw "not a footer sidecar"
  let (slot, r) ← r.nat 8
  let (bankHash, r) ← r.take 32
  let (lthash, r) ← r.take 2048
  let (capitalization, r) ← r.nat 8
  let (hasFooter, r) ← r.nat 1
  if hasFooter = 0 then return { slot, bankHash, lthash, capitalization, footer := none, post := #[] }
  let (time, r) ← r.nat 8
  let (_, r) ← r.take 32
  let (planOk, r) ← r.nat 1
  if planOk = 0 then throw "sidecar without a reward plan"
  let (hasReward, r) ← r.nat 1
  let (rewardSlot, r) ← r.nat 8
  let (rewardTime, r) ← r.i64
  let (totalStake, r) ← r.nat 8
  let (maxReward, r) ← r.nat 8
  let (slotsPerEpoch, r) ← r.nat 8
  let (migrationEpoch, r) ← r.nat 8
  let (_, r) ← r.nat 8
  let (hasFinal, r) ← r.nat 1
  let (finalSlot, r) ← r.nat 8
  let (finalTime, r) ← r.i64
  let (leaderVote, r) ← r.key
  let signer (r : Rd) : Except String ((Pubkey × Nat) × Rd) := do
    let (k, r) ← r.key; let (stake, r) ← r.nat 8; pure ((k, stake), r)
  let (n, r) ← r.nat 4
  let (rewardSigners, r) ← Rd.many signer n r
  let (m, r) ← r.nat 4
  let (finalSigners, r) ← Rd.many signer m r
  let (cnt, r) ← r.nat 4
  let (post, r) ← Rd.many Rd.acct cnt r
  if r.pos ≥ bytes.size then throw "sidecar without validator tables (re-dump with the current patch)"
  let validator (r : Rd) : Except String ((Pubkey × Pubkey × Nat × ByteArray × Bool × Nat) × Rd) := do
    let (vote, r) ← r.key
    let (node, r) ← r.key
    let (stake, r) ← r.nat 8
    let (bls, r) ← r.take 48
    let (ok, r) ← r.nat 1
    let (rank, r) ← r.nat 2
    pure ((vote, node, stake, bls, ok ≠ 0, rank), r)
  let certTable (r : Rd) : Except String ((Array (Pubkey × Pubkey × Nat × ByteArray × Bool × Nat) × List Nat) × Rd) := do
    let (present, r) ← r.nat 1
    if present = 0 then return ((#[], []), r)
    let (n, r) ← r.nat 4
    let (vs, r) ← Rd.many validator n r
    let (m, r) ← r.nat 4
    let (ranks, r) ← Rd.many (fun r => r.nat 2) m r
    pure ((vs, ranks.toList), r)
  let ((rewardTable, rewardRanks), r) ← certTable r
  let ((finalTable, finalRanks), _) ← certTable r
  let table := if rewardTable.isEmpty then finalTable else rewardTable
  let footer : Footer :=
    { producerTimeNanos := time
      reward := if hasReward = 0 then none else some { slot := rewardSlot, ranks := rewardRanks }
      final := if hasFinal = 0 then none else some { slot := finalSlot, ranks := finalRanks } }
  let plan : FooterPlan :=
    { leaderVote
      reward := if hasReward = 0 then none else some
        { slot := rewardSlot, timeNanos := rewardTime, totalStake, maxReward, slotsPerEpoch
          migrationEpoch, signers := rewardSigners.toList }
      final := if hasFinal = 0 then none else some
        { slot := finalSlot, timeNanos := finalTime, signers := finalSigners.toList.map (·.1) } }
  return { slot, bankHash, lthash, capitalization, footer := some footer, plan := some plan, post
           validators := table.map fun (vote, node, stake, bls, ok, _) => (vote, node, stake, bls, ok) }

/-- Give the stakes of the block context the BLS keys of the sidecar (the
context does not carry them), after checking that both describe the same
validators. -/
def withBls (s : Side) (setup : BlockTest.Setup) : Except String BlockTest.Setup := do
  let keys : Std.HashMap ByteArray (Pubkey × Nat × ByteArray × Bool) :=
    s.validators.foldl (fun t (vote, node, stake, bls, ok) => t.insert vote.bytes (node, stake, bls, ok)) {}
  if keys.size ≠ setup.bank.leaderStakes.size then
    throw s!"validator sets differ: {keys.size} in the sidecar, {setup.bank.leaderStakes.size} in the block context"
  let stakes ← setup.bank.leaderStakes.mapM fun v =>
    match keys[v.vote.bytes]? with
    | some (node, stake, bls, ok) =>
      if node ≠ v.node || stake ≠ v.stake then throw "validator sets differ in an identity or a stake"
      else pure { v with blsPubkey := if ok then some bls else none }
    | none => throw "validator of the block context missing in the sidecar"
  return { setup with bank := { setup.bank with leaderStakes := stakes }, leaderStakes := stakes }

/-- Compare the footer plan the model derives on `b` with Firedancer's. -/
def planDiffs (b : SlotBank) (s : Side) : Array String := Id.run do
  let (some f, some want) := (s.footer, s.plan) | return #[]
  match Alpenglow.plan b f with
  | .error e => return #[s!"footer plan: {e}"]
  | .ok none => return #["footer plan: the model finds the footer invalid"]
  | .ok (some got) =>
    let mut errs := #[]
    if got.leaderVote ≠ want.leaderVote then
      errs := errs.push s!"footer plan: leader vote account {BlockTest.hex got.leaderVote.bytes}, Firedancer {BlockTest.hex want.leaderVote.bytes}"
    let canon (l : List Pubkey) : List String := (l.map fun k => BlockTest.hex k.bytes).mergeSort (· ≤ ·)
    match got.reward, want.reward with
    | some g, some w =>
      if canon (g.signers.map (·.1)) ≠ canon (w.signers.map (·.1))
          || (g.signers.map (·.2)).foldl (· + ·) 0 ≠ (w.signers.map (·.2)).foldl (· + ·) 0 then
        errs := errs.push s!"footer plan: reward signers differ ({g.signers.length} computed, {w.signers.length} in the dump)"
      if (g.timeNanos, g.totalStake, g.maxReward, g.slotsPerEpoch, g.migrationEpoch)
          ≠ (w.timeNanos, w.totalStake, w.maxReward, w.slotsPerEpoch, w.migrationEpoch) then
        errs := errs.push s!"footer plan: reward (time, total stake, budget, slots per epoch, migration epoch) {(g.timeNanos, g.totalStake, g.maxReward, g.slotsPerEpoch, g.migrationEpoch)}, Firedancer {(w.timeNanos, w.totalStake, w.maxReward, w.slotsPerEpoch, w.migrationEpoch)}"
    | none, none => pure ()
    | _, _ => errs := errs.push "footer plan: reward certificate present on one side only"
    match got.final, want.final with
    | some g, some w =>
      if canon g.signers ≠ canon w.signers then
        errs := errs.push s!"footer plan: finalization signers differ ({g.signers.length} computed, {w.signers.length} in the dump)"
      if g.timeNanos ≠ w.timeNanos then
        errs := errs.push s!"footer plan: finalization time {g.timeNanos}, Firedancer {w.timeNanos}"
    | none, none => pure ()
    | _, _ => errs := errs.push "footer plan: finalization certificate present on one side only"
    return errs

/-- Run the model on a dumped block and compare with what Firedancer
computed. -/
def check (ctx side : ByteArray) (post : Option ByteArray := none) : Except String (Array String) := do
  let s ← parseSide side
  let some input := Pb.decode ctx | throw "undecodable block context"
  if s.footer.isNone then throw "unmodelled: block without footer"
  let setup ← withBls s (← BlockTest.setupCtx input (ownParent := false))
  let r ← BlockTest.runBank setup setup.bank input (ownParent := false) (footer := s.footer)
  let mut errs : Array String := #[]
  if !r.o.valid then errs := errs.push "the model rejects the block"
  if r.o.bankHash ≠ s.bankHash then
    errs := errs.push s!"bank hash {BlockTest.hex r.o.bankHash}, expected {BlockTest.hex s.bankHash}"
  if r.o.bank.capitalization ≠ s.capitalization then
    errs := errs.push s!"capitalization {r.o.bank.capitalization}, expected {s.capitalization}"
  if r.o.bank.lthash ≠ s.lthash then errs := errs.push "lthash differs"
  errs := errs ++ planDiffs r.o.bank s ++ r.trace
  if !errs.isEmpty then
    let all ← match post with
      | some p => parsePost p
      | none => pure #[]
    -- Is Firedancer's lattice hash the parent's plus the changes to the
    -- dumped accounts?  And does the model write outside the dump?
    if post.isSome then
      let some bankm := input.sub 6 | throw "bad bank"
      let some acctMsgs := input.subs 2 | throw "bad accounts"
      let pre ← acctMsgs.mapM parseAcct
      let preTable : Std.HashMap ByteArray Account := pre.foldr (init := {}) fun a t =>
        if a.lamports = 0 then t else
          t.insert a.address.bytes { lamports := a.lamports, data := a.data.getD ByteArray.empty
                                     owner := a.owner, executable := a.executable }
      let explained := all.foldl (init := bankm.bytes 12) fun h (k, a) =>
        LtHash.update h k (preTable[k.bytes]?.getD emptyAccount) (if a.lamports = 0 then emptyAccount else a)
      errs := errs.push (if explained = s.lthash then "Firedancer's lthash is explained by the dumped accounts"
        else "Firedancer's lthash is NOT explained by the dumped accounts")
      let dumped : Std.HashSet ByteArray := all.foldl (fun t (k, _) => t.insert k.bytes) {}
      for o in r.o.results do
        for k in o.keys, w in o.writable do
          if w && !dumped.contains k.bytes then
            errs := errs.push s!"the model writes {BlockTest.hex k.bytes}, which is not in the dump"
    for (k, a) in s.post ++ all do
      let got := r.o.bank.get k
      if a.lamports = 0 then
        if got.lamports ≠ 0 then errs := errs.push s!"account {BlockTest.hex k.bytes} exists, expected none"
      else if got.lamports ≠ a.lamports || got.owner ≠ a.owner || got.data ≠ a.data
          || got.executable ≠ a.executable then
        let off := (List.range (min got.data.size a.data.size)).find? fun i => got.data.get! i ≠ a.data.get! i
        errs := errs.push s!"account {BlockTest.hex k.bytes}: lamports {got.lamports}/{a.lamports} size {got.data.size}/{a.data.size} first data difference at {off}"
  return errs

/-- Pre-state of the accounts of a dumped transaction fixture. -/
def fixturePre (bytes : ByteArray) : Except String (ByteArray × Array AcctState) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  let some tx := input.sub 1 | throw "bad txn"
  let some acctMsgs := input.subs 2 | throw "bad accounts"
  return (tx.bytes 4, ← acctMsgs.mapM parseAcct)

/-- Run a dumped block and, before each transaction, compare the model's
accounts with the pre-state Firedancer recorded for that transaction. -/
def traceBlock (ctx side : ByteArray) (pre : Std.HashMap ByteArray (Array AcctState)) :
    Except String (Array String) := do
  let s ← parseSide side
  let some input := Pb.decode ctx | throw "undecodable block context"
  let probe (i : Nat) (sig : ByteArray) (b : SlotBank) : Array String :=
    match pre[sig]? with
    | none => #[s!"txn {i} {BlockTest.hex (sig.extract 0 8)}: no fixture"]
    | some accts => accts.filterMap fun a =>
      let got := b.get a.address
      let data := a.data.getD ByteArray.empty
      if got.lamports ≠ a.lamports || (a.lamports ≠ 0 && (got.data ≠ data || got.owner ≠ a.owner)) then
        some s!"txn {i} {BlockTest.hex (sig.extract 0 8)}: before it, account {BlockTest.hex a.address.bytes} lamports {got.lamports}/{a.lamports} size {got.data.size}/{data.size}"
      else none
  let setup ← withBls s (← BlockTest.setupCtx input (ownParent := false))
  let r ← BlockTest.runBank setup setup.bank input (ownParent := false) (footer := s.footer) (probe := probe)
  return r.trace

end Svm.Harness.MainnetBlock
