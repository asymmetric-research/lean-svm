import Svm.Harness.TxnTest

/-! Decoding a Firedancer BlockContext does not choose a parent or make
fixture accounts. `fixtureBank` and `replayBank` give the decoded fields
their respective interpretations. -/

namespace Svm.Harness

/-- Only the versioned epoch extension supplies activation slots and genesis
timing. A long list of accounts in an ordinary context is not evidence of this. -/
inductive CaptureHeader where
  | ordinary (enabled : List Feature) (nsPerSlot : Nat)
  | epoch (activationSlots : Array Nat) (nsPerSlot : Nat) (slotsPerYear : Float)

def CaptureHeader.features (h : CaptureHeader) (slot : Nat) : FeatureSet :=
  match h with
  | .ordinary enabled _ => .ofList enabled
  | .epoch slots .. =>
    let atSlot := fun (g : Feature) => slots.getD g.ctorIdx Epoch.u64Max
    ⟨fun g => atSlot g ≤ slot, atSlot⟩

private def readHeader (input bank : Pb.Msg) : Except String CaptureHeader := do
  let some fmsg := bank.sub 16 | throw "bad features"
  if input.nat 100 == 1 then
    let slots := input.fixed64s 102
    if slots.size != Feature.all.size || !input.has 103 || !input.has 104 then
      throw "incomplete epoch capture header"
    return .epoch slots (input.nat 103) (Float.ofBits (UInt64.ofNat (input.nat 104)))
  return .ordinary (← parseFeatureList fmsg) (loadLE (bank.bytes 7) 0 16)

structure VoteSnapshots where
  t1 : Array Epoch.Validator
  t2 : Array Epoch.Validator
  t3 : Array Epoch.Validator
  /-- T−3 through T−5 leader sets, relative to the parent epoch. -/
  previous : Array (Array VoteStake)

/-- T−1 supplies the syscall stake snapshot. A missing repeated field
denotes an empty snapshot in the protobuf format. -/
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

private def readSnapshot (bank : Pb.Msg) (field : Nat) : Except String (Array Epoch.Validator) := do
  let some rows := bank.subs field | throw "bad epoch stakes"
  rows.mapM fun v => do
    let some vote := Pubkey.ofBytes? (v.bytes 1) | throw "bad vote address"
    let some node := Pubkey.ofBytes? (v.bytes 2) | throw "bad node address"
    let v4 := v.nat 6 == 2
    let some cs := v.subs 5 | throw "bad epoch credits"
    pure { vote, node, stake := v.nat 3
           blockRevenueCollector := if v4 then (Pubkey.ofBytes? (v.bytes 8)).getD node else node
           blockRevenueCommissionBps := if v4 then v.nat 9 % 65536 else 10000
           commission := if v4 then v.nat 4 % 65536 else (v.nat 4 / 100 % 256)*100
           pending := if v4 then v.nat 10 else 0
           collector := if v4 then (Pubkey.ofBytes? (v.bytes 7)).getD vote else vote
           credits := (cs.filter fun m => !(m.nat 1 == Epoch.u64Max && m.nat 2 == Epoch.u64Max &&
               m.nat 3 == Epoch.u64Max)).map fun m => ⟨m.nat 1,m.nat 2,m.nat 3⟩ }

private def readSnapshots (input bank : Pb.Msg) (header : CaptureHeader) : Except String VoteSnapshots := do
  let t1 ← readSnapshot bank 17
  let t2 ← readSnapshot bank 18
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
  match header with
  | .ordinary .. => return ⟨t1, t2, sets[2]!, #[]⟩
  | .epoch .. =>
    if sets[0]!.size != t1.size || sets[1]!.size != t2.size then throw "incomplete epoch vote snapshots"
    return ⟨sets[0]!, sets[1]!, sets[2]!, (sets.extract 2 5).map (·.map (·.toVoteStake))⟩

/-- Typed facts from the context. Transaction messages stay together in
capture order so wire admission and fixture signatures use the same input. -/
structure BlockCapture where
  header : CaptureHeader
  accountRows : Array AcctState
  messages : Array Pb.Msg
  slot : Nat
  parentSlot : Nat
  height : Nat
  queue : Array (ByteArray × Nat)
  fees : FeeRateGovernor
  lamportsPerSignature : Nat
  capitalization : Nat
  lthash : ByteArray
  parentBankHash : ByteArray
  parentSignatureCount : Nat
  poh : ByteArray
  epochStakes : EpochStakes
  votes : VoteSnapshots
  inflation : Epoch.InflationParams

def BlockCapture.decode (input : Pb.Msg) : Except String BlockCapture := do
  let some bank := input.sub 6 | throw "bad bank"
  let header ← readHeader input bank
  let slot := bank.nat 4
  let f := header.features slot
  if !f.meetsBaseline then
    throw s!"baseline: fixture disables {repr f.baselineViolations}, active on mainnet"
  let some accts := input.subs 2 | throw "bad accounts"
  let accountRows ← accts.mapM parseAcct
  let some queue := bank.subs 1 | throw "bad blockhash queue"
  let some fees := bank.sub 3 | throw "bad fee rate governor"
  let some messages := input.subs 1 | throw "bad txns"
  let epochStakes ← readEpochStakes bank
  let votes ← readSnapshots input bank header
  let some inflation := bank.sub 8 | throw "bad inflation"
  let readFloat (field : Nat) := Float.ofBits (UInt64.ofNat (inflation.nat field))
  let lthash := bank.bytes 12
  let parentBankHash := bank.bytes 11
  if lthash.size != LtHash.size || parentBankHash.size != 32 then throw "bad parent hashes"
  return { header, accountRows, messages, slot, parentSlot := bank.nat 5, height := bank.nat 9
           queue := queue.map fun e => (e.bytes 1, e.nat 2)
           fees := ⟨fees.nat 1, fees.nat 2, fees.nat 3, fees.nat 4, fees.nat 5⟩
           lamportsPerSignature := bank.nat 2, capitalization := bank.nat 6, lthash, parentBankHash
           parentSignatureCount := bank.nat 13, poh := bank.bytes 10, epochStakes, votes
           inflation := { initial := readFloat 1, terminal := readFloat 2, taper := readFloat 3
                          foundation := readFloat 4, foundationTerm := readFloat 5 } }

/-- No binding: the dump did not report this address. A binding to `none`:
it explicitly reported zero lamports. The first protobuf row wins on duplicates. -/
structure CapturedAccounts where
  observed : Std.HashMap ByteArray (Option Account)
  keys : Array Pubkey
  stakeKeys : Array Pubkey

def CapturedAccounts.ofRows (rows : Array AcctState) : CapturedAccounts :=
  let observed := rows.foldr (init := {}) fun a t =>
    t.insert a.address.bytes (if a.lamports = 0 then none else some
      { lamports := a.lamports, data := a.data.getD .empty, owner := a.owner, executable := a.executable })
  ⟨observed, rows.map (·.address), (rows.filter (·.owner == Pubkey.stakeProgram)).map (·.address)⟩

def CapturedAccounts.lookup (a : CapturedAccounts) (k : Pubkey) : Option Account :=
  a.observed[k.bytes]?.join

def CapturedAccounts.store (a : CapturedAccounts) : AccountStore :=
  a.keys.foldl (init := {}) fun s k =>
    match a.lookup k with | some v => s.put k v | none => s

/-- Why a starting bank can (or cannot) enumerate epoch accounts. This is
provenance in the harness; `Epoch.Inputs` only needs the resulting capability. -/
inductive EpochAccountSource where
  | sparseDump | epochSnapshot | fixtureConvention
  deriving DecidableEq, BEq

structure BankSeed where
  bank : SlotBank
  captured : CapturedAccounts
  epochSource : EpochAccountSource

structure BlockSetup extends BankSeed where
  programs : Exec.ProgramCache
  txns : Array Txn
  sigs : Array ByteArray
  poh : ByteArray

private def BlockCapture.bankSeed (c : BlockCapture) (accounts : CapturedAccounts)
    (store : AccountStore) (source : EpochAccountSource) (hardForks : List (Nat × Nat)) :
    Except String BankSeed := do
  let some rent := (store.lookup Pubkey.sysvarRent).bind (RentSysvar.decode ·.data) | throw "missing or invalid rent sysvar"
  let some scheduleAccount := store.lookup Pubkey.sysvarEpochSchedule | throw "block context lacks an epoch schedule"
  let some epochSchedule := EpochSchedule.decode scheduleAccount.data | throw "invalid epoch schedule"
  let pEpoch := EpochSchedule.epochOf epochSchedule c.parentSlot
  let prev := c.votes.previous.zipIdx.toList.filterMap fun (vs, i) =>
    if i+1 ≤ pEpoch then some (pEpoch-(i+1), vs) else none
  let (ns, year) := match c.header with
    | .ordinary _ ns => (ns, none)
    | .epoch _ ns year => (ns, some year)
  let coversEpochAccounts := match source with
    | .sparseDump => false
    | .epochSnapshot | .fixtureConvention => true
  let bank : SlotBank :=
    { features := c.header.features c.slot, slot := c.slot, parentSlot := c.parentSlot
      parentStore := store, rent, epochSchedule, hardForks
      slotParamsDefault := { nsPerSlot := ns }, blockhashQueue := c.queue, feeRateGovernor := c.fees
      lamportsPerSignature := c.lamportsPerSignature, capitalization := c.capitalization, lthash := c.lthash
      parentBankHash := c.parentBankHash, parentSignatureCount := c.parentSignatureCount
      leaderStakes := c.votes.t2.map (·.toVoteStake), epochStakes := c.epochStakes
      epochInputs := { height := some c.height, t1 := c.votes.t1, t2 := c.votes.t2, t3 := c.votes.t3
                       previousLeaders := prev, genesisSlotsPerYear := year, inflation := some c.inflation
                       featuresComplete := coversEpochAccounts
                       stakeOrder := if coversEpochAccounts then some accounts.stakeKeys else none } }
  return ⟨bank, accounts, source⟩

/-- Fixtures provide the whole test world. Only an ordinary fixture needs
synthetic accounts for enabled features; an explicit absence always wins. -/
def BlockCapture.fixtureBank (c : BlockCapture) : Except String BankSeed := do
  let accounts := CapturedAccounts.ofRows c.accountRows
  match c.header with
  | .epoch .. => c.bankSeed accounts accounts.store .epochSnapshot []
  | .ordinary enabled _ =>
    let features := FeatureSet.ofList enabled
    let mut store := accounts.store
    for f in Feature.all do
      if features.active f && !accounts.observed.contains f.address.bytes then
        let account : Account :=
          { owner := Pubkey.featureProgram, executable := false, lamports := 100000000
            data := (ByteArray.mk #[1]) ++ SlotBank.zeros 8 }
        store := store.put f.address account
    c.bankSeed accounts store .fixtureConvention []

/-- A replay seed uses only observed accounts. Hard forks aren't captured:
the parent's last-restart sysvar stands in for them at bootstrap. Later slots
derive a child of the carried bank, rather than replacing it with this seed. -/
def BlockCapture.replayBank (c : BlockCapture) : Except String BankSeed := do
  let accounts := CapturedAccounts.ofRows c.accountRows
  let restart := (accounts.lookup Pubkey.sysvarLastRestartSlot).bind (LastRestartSlot.decode ·.data)
  let forks := restart.toList.map fun r => (r.slot, 1)
  let source := match c.header with | .epoch .. => .epochSnapshot | .ordinary .. => .sparseDump
  c.bankSeed accounts accounts.store source forks

def BlockCapture.withTxns (c : BlockCapture) (seed : BankSeed) (txns : Array Txn) : BlockSetup :=
  let accounts := seed.captured.observed.fold (init := #[]) fun acc _ a =>
    match a with | some a => acc.push a | none => acc
  { seed with programs := Exec.ProgramCache.build seed.bank.features accounts, txns, poh := c.poh
              sigs := c.messages.map fun m => (m.bytesAll 4).getD 0 .empty }

def BlockCapture.fixtureSetup (c : BlockCapture) : Except String BlockSetup := do
  let seed ← c.fixtureBank
  return c.withTxns seed (← c.messages.mapM TxnTest.parseTxn)

/-- Execution-only replay. Signed paths attach only the admitted transactions. -/
def BlockCapture.replaySetup (c : BlockCapture) : Except String BlockSetup := do
  let seed ← c.replayBank
  return c.withTxns seed (← c.messages.mapM TxnTest.parseTxn)

end Svm.Harness
