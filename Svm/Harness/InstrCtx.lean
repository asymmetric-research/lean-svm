import Svm.Exec
import Svm.Conformance.Observable
import Svm.Harness.Protobuf

/-!
# Instruction fixtures: building the execution context

Turns a protosol `InstrContext` into the model's `TxnCtx` / `InstrInfo` /
`FeatureSet` the way Firedancer's harness does
(`fd_solfuzz_pb_instr_ctx_create`, `src/flamenco/runtime/tests/fd_instr_harness.c`),
which in turn mimics Agave's `mock_compile_message`:

* only the program and the accounts the instruction references enter the
  transaction account table, in input order;
* duplicate references OR their writable / signer flags;
* the program account is demoted to read-only unless the upgradeable
  loader is among the instruction's accounts.
-/

namespace Svm.Harness

structure AcctState where
  address : Pubkey
  lamports : Nat
  executable : Bool
  owner : Pubkey
  /-- `none`: the fixture carries only a hash of the data. -/
  data : Option ByteArray
  deriving Inhabited

def AcctState.toAccount (a : AcctState) : Account :=
  { lamports := a.lamports, data := a.data.getD .empty, executable := a.executable, owner := a.owner }

structure InstrFixtureCtx where
  programId : Pubkey
  accounts : Array AcctState
  /-- (index into `accounts`, writable, signer). -/
  instrAccounts : Array (Nat × Bool × Bool)
  data : ByteArray
  cuAvail : Nat
  features : FeatureSet

/-- The execution context a fixture describes. -/
structure InstrEnv where
  features : FeatureSet
  txn : TxnCtx
  instr : InstrInfo
  cu : Nat
  /-- Every input account, including those outside the message (sysvars). -/
  allAccounts : Array AcctState

def parseFeatureList (m : Pb.Msg) : Except String (List Feature) :=
  (m.fixed64s 1).toList.mapM fun id =>
    match Feature.ofIdPrefix? (UInt64.ofNat id) with
    | some f => .ok f
    | none => throw s!"unsupported feature id {id}"

def parseFeatures (m : Pb.Msg) : Except String FeatureSet :=
  FeatureSet.ofList <$> parseFeatureList m

def parseAcct (m : Pb.Msg) : Except String AcctState := do
  let some address := Pubkey.ofBytes? (m.bytes 1) | throw "bad account address"
  let some owner := Pubkey.ofBytes? (m.bytes 6) | throw "bad account owner"
  pure { address, lamports := m.nat 2, executable := m.bool 4, owner
         data := if m.has 8 then none else some (m.bytes 9) }

/-- Fields reported for an account in both instruction and transaction effects. -/
def accountEffects (m : Pb.Msg) : Conformance.AccountObservable :=
  ⟨m.nat 2, m.nat 8, m.bool 4, m.bytes 6⟩

def parseInstrCtx (m : Pb.Msg) : Except String InstrFixtureCtx := do
  let some programId := Pubkey.ofBytes? (m.bytes 1) | throw "bad program id"
  let some accts := m.subs 3 | throw "bad accounts"
  let accounts ← accts.mapM parseAcct
  let some ias := m.subs 4 | throw "bad instr accounts"
  let some fmsg := m.sub 10 | throw "bad features"
  let features ← parseFeatures fmsg
  pure { programId, accounts
         instrAccounts := ias.map fun a => (a.nat 1, a.bool 2, a.bool 3)
         data := m.bytes 5, cuAvail := m.nat 6, features }

def InstrFixtureCtx.toEnv (c : InstrFixtureCtx) : Except String InstrEnv := do
  let n := c.accounts.size
  for (idx, _, _) in c.instrAccounts do
    if idx ≥ n then throw "instruction account index out of range"
  let some programIdx := c.accounts.findIdx? (·.address = c.programId)
    | throw "program id not among accounts"
  let inMessage (i : Nat) : Bool := i == programIdx || c.instrAccounts.any (·.1 == i)
  -- Transaction index of each input account that is in the message.
  let mut txnIdx : Array Nat := Array.replicate n 0
  let mut cnt := 0
  let mut keys : Array Pubkey := #[]
  let mut accounts : Array Account := #[]
  for i in [0:n] do
    if inMessage i then
      let a := c.accounts[i]!
      txnIdx := txnIdx.set! i cnt
      cnt := cnt + 1
      keys := keys.push a.address
      accounts := accounts.push a.toAccount
  let upgradeable := Pubkey.bpfLoaderUpgradeable
  let upgradeablePresent := c.programId = upgradeable ||
    c.instrAccounts.any fun (idx, _, _) => c.accounts[idx]!.address = upgradeable
  let orFlag (idx : Nat) (sel : Nat × Bool × Bool → Bool) : Bool :=
    c.instrAccounts.any fun ia => ia.1 == idx && sel ia
  let instrAccounts : Array InstrAccount := c.instrAccounts.mapIdx fun j (idx, _, _) =>
    let w := orFlag idx (·.2.1)
    let w := if !upgradeablePresent && c.accounts[idx]!.address = c.programId then false else w
    { indexInTxn := txnIdx[idx]!, indexInCaller := j, isWritable := w
      isSigner := orFlag idx (·.2.2) }
  pure { features := c.features
         txn := { keys, accounts, txnInstrData := #[c.data] }
         instr := { programIdx := txnIdx[programIdx]!, accounts := instrAccounts, data := c.data }
         cu := c.cuAvail
         allAccounts := c.accounts }

/-- The transaction context after the harness pushed the instruction as
top-level instruction 0 (the syscall and serialization harnesses do this
themselves; executing the instruction does it otherwise). -/
def InstrEnv.pushed (e : InstrEnv) : Except String TxnCtx :=
  match (e.txn.beginTopLevel e.instr 0).push e.instr with
  | .ok t => pure t
  | .error err => throw s!"harness: instruction push failed ({repr err})"

/-- Sysvar cache from every input account carrying data. -/
def InstrFixtureCtx.sysvars (c : InstrFixtureCtx) : SysvarCache :=
  c.accounts.foldl (init := ({} : SysvarCache)) fun cache a =>
    match a.data with
    | some d => cache.restoreOne a.address a.lamports d
    | none => cache

/-- Program-data accounts of upgradeable programs among the inputs, as the
harness loads them into the transaction's executable list. -/
def InstrFixtureCtx.executables (c : InstrFixtureCtx) : Array (Pubkey × Account) := Id.run do
  let mut out := #[]
  for a in c.accounts do
    if a.owner ≠ Pubkey.bpfLoaderUpgradeable then continue
    let some d := a.data | continue
    let some (.program pd) := LoaderState.decode d | continue
    let some p := c.accounts.find? (·.address = pd) | continue
    let some pdData := p.data | continue
    -- A program-data account with data counts as existing even without
    -- lamports.
    let lamports := if p.lamports = 0 && pdData.size > 0 then 1 else p.lamports
    out := out.push (pd, { lamports, data := pdData, owner := p.owner, executable := p.executable })
  return out

/-- The execution environment the harness sets up around the instruction. -/
def InstrFixtureCtx.execEnv (c : InstrFixtureCtx) : Except String ExecEnv := do
  let sysvars := c.sysvars
  let some clock := sysvars.clock | throw "fixture lacks a valid clock"
  if sysvars.rent.isNone || sysvars.epochSchedule.isNone then
    throw "fixture lacks rent / epoch schedule"
  -- The harness's blockhash queue: a zero placeholder, replaced by the last
  -- entry of the recent blockhashes sysvar when that is non-empty.
  let zeroHash := (ByteArray.mk (Array.replicate 32 0), 0)
  let lastBlockhash := match sysvars.recentBlockhashes with
    | some d =>
      let n := loadLE d 0 8
      if n = 0 then zeroHash
      else
        let off := 8 + (n - 1) * 40
        (d.extract off (off + 32), loadLE d (off + 32) 8)
    | none => zeroHash
  -- The instruction harness keeps the accounts in memory only, so the bank
  -- finds no Alpenglow genesis certificate: `alpenglowMigrationSlot` stays
  -- `none` whatever the fixture contains.
  pure { features := c.features, sysvars, slot := loadLE clock 0 8, executables := c.executables
         epochStakes := .unavailable
         lastBlockhash }

/-- Firedancer: the program account is owned by the deprecated loader. -/
def InstrEnv.isDeprecated (e : InstrEnv) : Bool :=
  match e.txn.accounts[e.instr.programIdx]? with
  | some a => a.owner = Pubkey.bpfLoaderDeprecated
  | none => false

def InstrEnv.serializeCfg (e : InstrEnv) : SerializeCfg :=
  { vasAdjust := e.features.active .virtual_address_space_adjustments
    directMapping := e.features.active .account_data_direct_mapping
    directAccountPointers := e.features.active .direct_account_pointers_in_program_input }

end Svm.Harness
