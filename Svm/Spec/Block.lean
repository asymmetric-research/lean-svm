import Svm.Spec.Txn.Cost
import Svm.Spec.Hash.LtHash
import Svm.Spec.Leaders

/-!
# Blocks

Models: Firedancer `fd_runtime_block_execute_prepare`,
`fd_runtime_commit_txn`, `fd_runtime_block_execute_finalize`
(`src/flamenco/runtime/fd_runtime.c`), the sysvar updates in
`src/flamenco/runtime/sysvar/`, `fd_accdb_svm.c`, `fd_hashes.c`.
Agave: `runtime/src/bank.rs` (`Bank::new_from_parent`, `freeze`),
`runtime/src/bank/fee_distribution.rs`.

A block (slot) is processed in three steps:

1. *prepare*: derive the slot's fee rate, then update the sysvars that
   describe the slot (clock, slot hashes, last restart slot);
2. execute its transactions in order, committing each to the accounts;
3. *finalize*: register the block's hash as a recent blockhash, record the
   slot in the slot history, pay the collected fees to the leader, and
   compute the bank hash.

The bank hash commits to the parent's bank hash, the number of signatures,
the block's hash and the lattice hash of all accounts.

Not modelled yet (the entry points report them as gaps): what happens when
a slot starts a new epoch (feature activation, stake activation, rewards),
the distribution of partitioned epoch rewards, and the Alpenglow block
footer.
-/

namespace Svm

/-- `FeeRateGovernor`. -/
structure FeeRateGovernor where
  targetLamportsPerSignature : Nat
  targetSignaturesPerSlot : Nat
  minLamportsPerSignature : Nat
  maxLamportsPerSignature : Nat
  burnPercent : Nat

/-- A bank: the state of the chain in one slot. -/
structure SlotBank where
  features : FeatureSet
  slot : Nat
  parentSlot : Nat
  /-- The accounts that exist (hold lamports). -/
  account : Pubkey → Option Account
  /-- The accounts as the parent slot left them. -/
  parentAccount : Pubkey → Option Account
  /-- Rent parameters (bincode `Rent`). -/
  rent : ByteArray
  /-- Bincode `EpochSchedule`. -/
  epochSchedule : ByteArray
  /-- Genesis slot parameters, before feature-driven reductions. -/
  slotParamsDefault : SlotParams := {}
  /-- Recent blockhashes with their lamports per signature, oldest first. -/
  blockhashQueue : Array (ByteArray × Nat)
  feeRateGovernor : FeeRateGovernor
  /-- Lamports per signature of the newest blockhash. -/
  lamportsPerSignature : Nat
  /-- Total lamports in existence. -/
  capitalization : Nat
  /-- Lattice hash of all accounts. -/
  lthash : ByteArray
  parentBankHash : ByteArray
  parentSignatureCount : Nat
  /-- Slots of the cluster restarts so far. -/
  hardForks : List Nat := []
  /-- `readyProgram features`, or a function equal to it (see `ExecEnv.programLoader`). -/
  programLoader : Account → Option ReadyProgram := readyProgram features
  /-- The staked vote accounts the leader schedule of the current epoch is
  drawn from (the stakes of two epochs ago). -/
  leaderStakes : Array VoteStake := #[]
  /-- Cost of the transactions of this slot. -/
  cost : CostTracker := {}
  /-- A transaction did not fit in the block's cost limits: the block is
  invalid. -/
  costExceeded : Bool := false
  /-- The status cache: the transactions processed on this fork, by the
  blockhash they name, for the blockhashes still in the queue. -/
  processed : List (ByteArray × List Txn) := []
  /-- Collected in this slot. -/
  signatureCount : Nat := 0
  executionFees : Nat := 0
  priorityFees : Nat := 0

namespace SlotBank

def le (n v : Nat) : ByteArray := storeLE (ByteArray.mk (Array.replicate n 0)) 0 v n

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-- The state of an address; an account that does not exist reads as
empty. -/
def get (b : SlotBank) (key : Pubkey) : Account := (b.account key).getD emptyAccount

/-- Store an account state, keeping the lattice hash current.  An account
without lamports ceases to exist. -/
def put (b : SlotBank) (key : Pubkey) (a : Account) : SlotBank :=
  let old := b.account key
  let new := if a.lamports = 0 then none else some a
  { b with
    account := fun k => if k = key then new else b.account k
    lthash := LtHash.update b.lthash key (old.getD emptyAccount) (new.getD emptyAccount) }

/-- Firedancer `fd_accdb_svm_close_rw`: a write by the runtime itself, which
may create or destroy lamports. -/
def putTracked (b : SlotBank) (key : Pubkey) (a : Account) : SlotBank :=
  let before := (b.get key).lamports
  let b := b.put key a
  { b with capitalization := (b.capitalization + a.lamports + 2 ^ 64 - before) % 2 ^ 64 }

def rentExempt (b : SlotBank) (dataLen : Nat) : Nat := rentExemptMinimum b.rent dataLen

/-- Firedancer `fd_sysvar_account_update`: replace a sysvar's data.  A
sysvar account holds at least its rent exempt balance, and never less than
one lamport. -/
def setSysvar (b : SlotBank) (key : Pubkey) (data : ByteArray) : SlotBank :=
  let old := b.get key
  b.putTracked key
    { lamports := max old.lamports (max (b.rentExempt data.size) 1), data
      owner := Pubkey.sysvarOwner, executable := false }

/-- Firedancer `fd_sysvar_adjust_balance_for_rent`. -/
def toppedUp (b : SlotBank) (a : Account) : Account :=
  { a with lamports := max a.lamports (b.rentExempt a.data.size) }

def epoch (b : SlotBank) : Nat := EpochSchedule.epochOf b.epochSchedule b.slot
def parentEpoch (b : SlotBank) : Nat := EpochSchedule.epochOf b.epochSchedule b.parentSlot

/-- Effective parameters for this slot, including delayed reductions. -/
def slotParams (b : SlotBank) : SlotParams :=
  SlotParams.atSlot b.slotParamsDefault b.features b.epochSchedule b.slot

/-! ## Prepare -/

/-- Firedancer `fd_runtime_new_fee_rate_governor_derived`: the lamports per
signature move one step towards the value the parent's signature count
calls for.  (A target of zero signatures per slot, as on mainnet, fixes
them.) -/
def deriveFeeRate (b : SlotBank) : SlotBank :=
  let g := b.feeRateGovernor
  if g.targetSignaturesPerSlot > 0 then
    let minLps := max 1 (g.targetLamportsPerSignature / 2)
    let maxLps := g.targetLamportsPerSignature * 10 % 2 ^ 64
    let desired := min maxLps (max minLps
      ((g.targetLamportsPerSignature * min b.parentSignatureCount (2 ^ 32 - 1)) % 2 ^ 64
        / g.targetSignaturesPerSlot))
    let old := b.lamportsPerSignature
    let new :=
      if desired = old then desired
      else
        let step := max 1 (g.targetLamportsPerSignature / 20)
        -- Two's complement, as the C arithmetic on `long`.
        let moved := if desired > old then (old + step) % 2 ^ 64 else (old + 2 ^ 64 - step % 2 ^ 64) % 2 ^ 64
        min maxLps (max minLps moved)
    { b with
      feeRateGovernor := { g with minLamportsPerSignature := minLps, maxLamportsPerSignature := maxLps }
      lamportsPerSignature := new }
  else
    { b with
      feeRateGovernor := { g with minLamportsPerSignature := g.targetLamportsPerSignature
                                  maxLamportsPerSignature := g.targetLamportsPerSignature }
      lamportsPerSignature := g.targetLamportsPerSignature }

/-- Firedancer `fd_sysvar_clock_update_slot`: the clock of the new slot.
The timestamp stays the parent's (it is set from the block footer); a new
epoch starts at that timestamp.  `none` if there is no clock to update. -/
def updateClock (b : SlotBank) : Option SlotBank := do
  let old ← b.account Pubkey.sysvarClock
  if old.data.size < 40 then none
  let unixTimestamp := loadLE old.data 32 8
  let epochStart := if b.parentEpoch ≠ b.epoch then unixTimestamp else loadLE old.data 8 8
  return b.setSysvar Pubkey.sysvarClock
    (le 8 b.slot ++ le 8 epochStart ++ le 8 b.epoch
      ++ le 8 (EpochSchedule.leaderScheduleEpochOf b.epochSchedule b.slot) ++ le 8 unixTimestamp)

/-- Size of the slot hashes sysvar. -/
def slotHashesSize : Nat := 20488
/-- Entries the slot hashes sysvar holds. -/
def slotHashesCap : Nat := 512

/-- Firedancer `fd_sysvar_slot_hashes_update`: record the parent's bank hash,
newest first.  `none` if the sysvar is malformed. -/
def updateSlotHashes (b : SlotBank) : Option SlotBank := do
  let b := if (b.account Pubkey.sysvarSlotHashes).isNone then
      b.setSysvar Pubkey.sysvarSlotHashes (zeros slotHashesSize)
    else b
  let acc ← b.account Pubkey.sysvarSlotHashes
  if acc.owner ≠ Pubkey.sysvarOwner || acc.data.size < slotHashesSize then none
  let cnt := loadLE acc.data 0 8
  if cnt > slotHashesCap then none
  let data :=
    match (List.range cnt).find? fun i => loadLE acc.data (8 + 40 * i) 8 == b.parentSlot with
    | some i => b.parentBankHash.copySlice 0 acc.data (16 + 40 * i) 32
    | none =>
      let keep := min cnt (slotHashesCap - 1)
      let shifted := acc.data.copySlice 8 acc.data 48 (40 * keep)
      let d := storeLE shifted 8 b.parentSlot 8
      let d := b.parentBankHash.copySlice 0 d 16 32
      storeLE d 0 (keep + 1) 8
  return b.putTracked Pubkey.sysvarSlotHashes (b.toppedUp { acc with data })

/-- Firedancer `fd_sysvar_last_restart_slot_update`: written only when it
changes. -/
def updateLastRestartSlot (b : SlotBank) : SlotBank :=
  let want := (b.hardForks.filter (· ≤ b.slot)).foldl max 0
  let have? := (b.account Pubkey.sysvarLastRestartSlot).bind fun a =>
    if a.data.size = 8 then some (loadLE a.data 0 8) else none
  if have? = some want then b else b.setSysvar Pubkey.sysvarLastRestartSlot (le 8 want)

/-- Firedancer `fd_runtime_block_sysvar_update_pre_execute` for a slot other
than genesis. -/
def prepare (b : SlotBank) : Option SlotBank := do
  let b ← b.deriveFeeRate.updateClock
  let b ← b.updateSlotHashes
  return b.updateLastRestartSlot

/-! ## Transactions -/

/-- The sysvars a transaction sees: those stored in the accounts. -/
def sysvars (b : SlotBank) : SysvarCache :=
  [Pubkey.sysvarClock, Pubkey.sysvarEpochRewards, Pubkey.sysvarEpochSchedule,
   Pubkey.sysvarLastRestartSlot, Pubkey.sysvarRecentBlockhashes, Pubkey.sysvarRent,
   Pubkey.sysvarSlotHashes, Pubkey.sysvarStakeHistory].foldl (init := {}) fun c k =>
    match b.account k with
    | some a => c.restoreOne k a.lamports a.data
    | none => c

/-- Firedancer `fd_txncache_query`. -/
def isProcessed (b : SlotBank) (tx : Txn) : Bool :=
  b.processed.any fun (h, txs) => h = tx.recentBlockhash && txs.contains tx

/-- Firedancer `fd_txncache_insert`. -/
def recordProcessed (b : SlotBank) (tx : Txn) : SlotBank :=
  let h := tx.recentBlockhash
  { b with processed :=
      if b.processed.any (·.1 = h) then
        b.processed.map fun (g, txs) => if g = h then (g, tx :: txs) else (g, txs)
      else (h, [tx]) :: b.processed }

def toBank (b : SlotBank) : Bank :=
  { features := b.features, slot := b.slot, sysvars := b.sysvars
    blockhashQueue := b.blockhashQueue, account := b.account
    parentAccount := b.parentAccount, programLoader := b.programLoader
    alreadyProcessed := b.isProcessed }

/-- One step of storing a successful transaction's accounts: account `i`,
if it is writable (Firedancer `fd_runtime_commit_txn`, success branch). -/
def commitStep (o : TxnOutcome) (b : SlotBank) (i : Nat) : SlotBank :=
  match o.keys[i]?, o.after[i]?, o.writable[i]? with
  | some k, some a, some true => b.put k a
  | _, _, _ => b

/-- What a failed transaction stores: its nonce account, advanced, then its
fee payer, charged; the nonce account first, so that a fee payer that is
also the nonce account gets both (Firedancer `fd_runtime_commit_txn`,
failure branch). -/
def rollback (b : SlotBank) (o : TxnOutcome) : SlotBank :=
  let b := match o.nonce with
    | some n =>
      match o.keys[n.index]?, o.before[n.index]? with
      | some k, some a =>
        b.put k { a with data := n.advancedData
                         lamports := if n.index = 0 then o.feePayerLamports else a.lamports }
      | _, _ => b
    | none => b
  if (o.nonce.map (·.index)) = some 0 then b
  else match o.keys[0]?, o.before[0]? with
    | some k, some a => b.put k { a with lamports := o.feePayerLamports }
    | _, _ => b

/-- Firedancer `fd_runtime_commit_txn`.  A successful transaction stores the
accounts it may write.  A failed one still pays its fee, and advances its
nonce if it has one.  Fees are held back until the end of the slot. -/
def commitAccounts (b : SlotBank) (numSignatures : Nat) (o : TxnOutcome) : SlotBank :=
  match o.stage with
  | .rejected => b
  | .noop => { b with signatureCount := b.signatureCount + numSignatures }
  | .feesOnly | .executed =>
    let b := if o.error.isNone then (List.range o.keys.size).foldl (commitStep o) b else b.rollback o
    { b with signatureCount := b.signatureCount + numSignatures
             executionFees := b.executionFees + o.signatureFee
             priorityFees := b.priorityFees + o.priorityFee }

/-- Firedancer `fd_runtime_commit_txn` with its cost accounting: a
transaction that is included must also fit in the block. -/
def commit (b : SlotBank) (tx : Txn) (o : TxnOutcome) : SlotBank :=
  if o.stage = .rejected then b
  else
    let b := b.commitAccounts tx.numSignatures o
    let writable := (List.range o.keys.size).filterMap fun i =>
      if o.writable.getD i false then o.keys[i]? else none
    match b.cost.tryAdd b.features b.slotParams writable (txnCost b.features tx o) with
    | some cost =>
      -- A transaction with a durable nonce is not recorded: its nonce
      -- cannot be used again.
      let b := { b with cost }
      if o.nonce.isNone then b.recordProcessed tx else b
    | none => { b with costExceeded := true }

/-! ## Finalize -/

/-- `MAX_RECENT_BLOCKHASHES`: live entries of the blockhash queue. -/
def blockhashQueueMax : Nat := 301
/-- Entries of the recent blockhashes sysvar. -/
def recentBlockhashesCap : Nat := 150
def recentBlockhashesSize : Nat := 6008

/-- Firedancer `fd_sysvar_recent_hashes_update`: register the block's hash
and publish the newest hashes, newest first. -/
def updateRecentBlockhashes (b : SlotBank) (blockhash : ByteArray) : SlotBank :=
  let q := if b.blockhashQueue.size ≥ blockhashQueueMax then b.blockhashQueue.extract 1 b.blockhashQueue.size
    else b.blockhashQueue
  let q := q.push (blockhash, b.lamportsPerSignature)
  let n := min q.size recentBlockhashesCap
  let entries := (List.range n).foldl (init := le 8 n) fun acc i =>
    let (h, lps) := q[q.size - 1 - i]!
    acc ++ h ++ le 8 lps
  -- A blockhash that left the queue cannot be named any more; its part of
  -- the status cache goes with it.
  let b := { b with blockhashQueue := q
                    processed := b.processed.filter fun (h, _) => q.any (·.1 = h) }
  b.setSysvar Pubkey.sysvarRecentBlockhashes (entries ++ zeros (recentBlockhashesSize - entries.size))

/-- Slots the slot history covers. -/
def slotHistoryMaxEntries : Nat := 1024 * 1024
def slotHistoryWords : Nat := slotHistoryMaxEntries / 64
def slotHistorySize : Nat := 131097

/-- Set or clear the bit of `slot` in a bit vector of `words` 64-bit words
starting at byte 9. -/
def slotHistoryBit (data : ByteArray) (words slot : Nat) (value : Bool) : ByteArray :=
  let i := 9 + (slot / 64 % words) * 8 + slot % 64 / 8
  let mask : UInt8 := UInt8.ofNat (2 ^ (slot % 8))
  let byte := data.get! i
  data.set! i (if value then byte ||| mask else byte &&& ~~~mask)

/-- The slot history account after this slot: the slot is marked as
processed and the slots skipped since the last one as not.  `none` if the
sysvar is malformed. -/
def slotHistoryAccount (b : SlotBank) : Option Account := do
  let fresh : Account :=
    -- `SlotHistory::default()`: slot 0 is set, the next slot is 1.
    let d := zeros slotHistorySize
    let d := d.set! 0 1
    let d := storeLE d 1 slotHistoryWords 8
    let d := storeLE d 9 1 8
    let d := storeLE d (9 + 8 * slotHistoryWords) slotHistoryMaxEntries 8
    let d := storeLE d (17 + 8 * slotHistoryWords) 1 8
    { lamports := 0, data := d, owner := Pubkey.sysvarOwner, executable := false }
  let acc := (b.account Pubkey.sysvarSlotHistory).getD fresh
  if acc.owner ≠ Pubkey.sysvarOwner then none
  let d := acc.data
  -- `fd_sysvar_slot_history_validate`
  if d.size < 17 then none
  let hasBits := (d.get! 0).toNat
  if hasBits > 1 then none
  if hasBits = 1 && (d.size < 25 || loadLE d 1 8 * 8 + 25 > d.size) then none
  let d ← if hasBits = 1 then pure d
    else if d.size < slotHistorySize then none
    else
      let d := d.set! 0 1
      let d := storeLE d 1 slotHistoryWords 8
      let d := (zeros (8 * slotHistoryWords)).copySlice 0 d 9 (8 * slotHistoryWords)
      let d := storeLE d (9 + 8 * slotHistoryWords) slotHistoryMaxEntries 8
      pure (storeLE d (17 + 8 * slotHistoryWords) 0 8)
  let words := loadLE d 1 8
  if words = 0 then return { acc with data := d }
  if words * 8 + 25 > d.size then none
  let footer := 9 + 8 * words
  let next := loadLE d (footer + 8) 8
  let d :=
    if b.slot > next && b.slot - next ≥ slotHistoryMaxEntries then
      (zeros (8 * words)).copySlice 0 d 9 (8 * words)
    else (List.range (b.slot - next)).foldl (init := d) fun d i => slotHistoryBit d words (next + i) false
  let d := slotHistoryBit d words b.slot true
  let d := storeLE d (footer + 8) ((b.slot + 1) % 2 ^ 64) 8
  return { acc with data := d }

/-- Firedancer `fd_sysvar_slot_history_update`. -/
def updateSlotHistory (b : SlotBank) : Option SlotBank :=
  b.slotHistoryAccount.map fun a => b.putTracked Pubkey.sysvarSlotHistory (b.toppedUp a)

/-- The leader of the slot, from the leader schedule of its epoch. -/
def leader (b : SlotBank) : Option VoteStake :=
  Leaders.leaderAt b.leaderStakes b.epoch (b.slot - EpochSchedule.firstSlotOf b.epochSchedule b.epoch)

/-- Firedancer `fd_runtime_validate_fee_collector`: before SIMD-0232 the
leader's identity collects the fees, if it is a system account that the
deposit leaves in a valid rent state. -/
def depositToIdentity (b : SlotBank) (key : Pubkey) (fee : Nat) : Option SlotBank :=
  let a := b.get key
  if a.owner ≠ Pubkey.systemProgram then none
  else if a.lamports + fee ≥ 2 ^ 64 then none
  else if !staticRentTransitionAllowed b.rent a.lamports (a.lamports + fee) a.data.size
      (b.features.active .relax_post_exec_min_balance_check) then none
  else some (b.putTracked key { a with lamports := a.lamports + fee })

/-- Firedancer `fd_runtime_validate_block_revenue_collector`: with SIMD-0232
the collector named by the leader's vote account collects the fees.  Other
than the vote account itself it must be an ordinary system account that is
rent exempt afterwards. -/
def depositToCollector (b : SlotBank) (leader : VoteStake) (fee : Nat) : Option SlotBank :=
  let key := leader.blockRevenueCollector
  let a := b.get key
  let post := a.lamports + fee
  if post ≥ 2 ^ 64 then none
  else
    let ok := key = leader.vote ||
      (a.owner = Pubkey.systemProgram && !reservedKeys.contains key &&
        (key = Pubkey.incinerator || post ≥ b.rentExempt a.data.size ||
          (b.features.active .relax_post_exec_min_balance_check && a.lamports ≠ 0)))
    if ok then some (b.putTracked key { a with lamports := post }) else none

/-- Offset of `pending_delegator_rewards` in a vote account, by state
version: V4 (discriminant 3, 3762 bytes) and V5 (discriminant 4, 951
bytes); `none` for any other state or size (Firedancer
`pending_delegator_rewards_off`). -/
def pendingDelegatorRewardsOffset (d : ByteArray) : Option Nat :=
  if d.size < 4 then none
  else match loadLE d 0 4 with
    | 3 => if d.size = 3762 then some 136 else none
    | 4 => if d.size = Vote.stateV5Size then some 144 else none
    | _ => none

/-- Firedancer `fd_runtime_deposit_delegator_fees` (SIMD-0123): the
delegators' share goes to the leader's vote account and is recorded
there. -/
def depositToDelegators (b : SlotBank) (vote : Pubkey) (fee : Nat) : Option SlotBank := do
  let a ← b.account vote
  if a.owner ≠ Pubkey.voteProgram || a.lamports + fee ≥ 2 ^ 64 then none
  let off ← pendingDelegatorRewardsOffset a.data
  let pending := loadLE a.data off 8 + fee
  if pending ≥ 2 ^ 64 then none
  return b.putTracked vote
    { a with lamports := a.lamports + fee
             data := storeLE a.data off pending 8 }

/-- Firedancer `fd_runtime_settle_fees`: half of the signature fees is
burnt; the rest and the priority fees go to the leader.  What cannot be
deposited is burnt too.  `none` if there is a reward but no leader can be
determined. -/
def settleFees (b : SlotBank) : Option SlotBank := do
  let total := b.executionFees + b.priorityFees
  let reward := min (b.priorityFees + (b.executionFees - b.executionFees / 2)) (2 ^ 64 - 1)
  let b := { b with capitalization := (b.capitalization + 2 ^ 64 - total % 2 ^ 64) % 2 ^ 64
                    executionFees := 0, priorityFees := 0 }
  if reward = 0 then return b
  let leader ← b.leader
  let custom := b.features.active .custom_commission_collector
  let commission := if custom then leader.blockRevenueCommissionBps else 10000
  let validatorFee := if b.features.active .block_revenue_sharing then
      reward * min commission 10000 / 10000 else reward
  let delegatorFee := reward - validatorFee
  let b := if validatorFee = 0 then b
    else ((if custom then b.depositToCollector leader validatorFee
           else b.depositToIdentity leader.node validatorFee).getD b)
  let b := if delegatorFee = 0 then b
    else (b.depositToDelegators leader.vote delegatorFee).getD b
  return b

/-- The incinerator's lamports are burnt at the end of every slot. -/
def burnIncinerator (b : SlotBank) : SlotBank :=
  match b.account Pubkey.incinerator with
  | some a => b.putTracked Pubkey.incinerator { a with lamports := 0 }
  | none => b

/-- Firedancer `fd_hashes_hash_bank`. -/
def bankHash (b : SlotBank) (blockhash : ByteArray) : ByteArray :=
  Crypto.Sha256.hash
    (Crypto.Sha256.hash (b.parentBankHash ++ le 8 b.signatureCount ++ blockhash) ++ b.lthash)

/-- Firedancer `fd_runtime_block_execute_finalize` without a block footer:
the bank after the slot, and its bank hash. -/
def finalize (b : SlotBank) (blockhash : ByteArray) : Option (SlotBank × ByteArray) := do
  let b := if b.slot ≠ 0 then b.updateRecentBlockhashes blockhash else b
  let b ← b.updateSlotHistory
  let b ← b.settleFees
  let b := b.burnIncinerator
  return (b, b.bankHash blockhash)

end SlotBank

/-- A block: its transactions and its hash (the last PoH hash). -/
structure Block where
  txns : List Txn
  blockhash : ByteArray

structure BlockOutcome where
  bank : SlotBank
  bankHash : ByteArray
  results : List TxnOutcome
  /-- The first modelling gap reached, if any. -/
  unmodelled : Option String := none

/-- Execute the transactions of a block in order, each against the accounts
the previous ones left. -/
def executeBlockTxns (b : SlotBank) : List Txn → SlotBank × List TxnOutcome
  | [] => (b, [])
  | tx :: rest =>
    let o := executeTxn b.toBank tx
    let (b, os) := executeBlockTxns (b.commit tx o) rest
    (b, o :: os)

/-- Process one block on a bank that was set up for its slot.  `none` if
the sysvar accounts are not in a state a bank can have. -/
def executeBlock (b : SlotBank) (blk : Block) : Option BlockOutcome := do
  let b ← b.prepare
  let (b, results) := executeBlockTxns b blk.txns
  let (b, bankHash) ← b.finalize blk.blockhash
  return { bank := b, bankHash, results
           unmodelled := results.findSome? (·.unmodelled) }

/-- A block is valid only if each of its transactions could be included
and fit in the block's cost limits. -/
def BlockOutcome.valid (o : BlockOutcome) : Bool :=
  o.results.all (·.stage != .rejected) && !o.bank.costExceeded

/-- The bank of a later slot of the same epoch, built on a finished bank:
it sees the finished bank's accounts as its parent state and starts with
empty per-slot counters (Firedancer `fd_banks_clone_from_parent`). -/
def SlotBank.child (b : SlotBank) (bankHash : ByteArray) (slot : Nat) : SlotBank :=
  { b with slot, parentSlot := b.slot, parentAccount := b.account
           parentBankHash := bankHash, parentSignatureCount := b.signatureCount
           signatureCount := 0, executionFees := 0, priorityFees := 0
           cost := {}, costExceeded := false }

/-- Process a chain of blocks, given with their slots, each on the bank the
previous one left.  `b` is the finished bank the first block builds on and
`bankHash` its bank hash.  Stops with `none` at a block that cannot be
executed; an invalid block or a modelling gap is reported in its outcome
and ends the chain.  Slots that start a new epoch are a modelling gap. -/
def executeBlocks (b : SlotBank) (bankHash : ByteArray) :
    List (Nat × Block) → Option (List BlockOutcome)
  | [] => some []
  | (slot, blk) :: rest => do
    let c := b.child bankHash slot
    if c.epoch ≠ c.parentEpoch then
      return [{ bank := c, bankHash, results := [], unmodelled := some "new epoch" }]
    let o ← executeBlock c blk
    if !o.valid || o.unmodelled.isSome then return [o]
    let os ← executeBlocks o.bank o.bankHash rest
    return o :: os

end Svm
