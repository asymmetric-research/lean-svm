import Svm.Spec.Runtime.SlotHistory
import Svm.Spec.EpochTransition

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

Epoch preparation runs before ordinary slot sysvar updates. A sparse
snapshot that lacks the required epoch inputs reports a gap.
-/

namespace Svm
namespace SlotBank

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
  let clock ← ClockSysvar.decode old.data
  let epochStart := if b.parentEpoch ≠ b.epoch then clock.unixTimestamp else clock.epochStartTimestamp
  return b.setSysvar Pubkey.sysvarClock (ClockSysvar.encode
    ⟨b.slot, epochStart, b.epoch, b.epochSchedule.leaderScheduleEpochOf b.slot, clock.unixTimestamp⟩)

/-- Firedancer `fd_sysvar_slot_hashes_update`: record the parent's bank hash,
newest first.  `none` if the sysvar is malformed. -/
def updateSlotHashes (b : SlotBank) : Option SlotBank := do
  let b := if (b.account Pubkey.sysvarSlotHashes).isNone then
      b.setSysvar Pubkey.sysvarSlotHashes (zeros SlotHashesSysvar.byteSize)
    else b
  let acc ← b.account Pubkey.sysvarSlotHashes
  guard (acc.owner == Pubkey.sysvarOwner && acc.data.size ≥ SlotHashesSysvar.byteSize)
  let hashes ← SlotHashesSysvar.decode acc.data
  let data := SlotHashesSysvar.encode (SlotHashesSysvar.record hashes b.parentSlot b.parentBankHash)
  return b.putTracked Pubkey.sysvarSlotHashes (b.toppedUp { acc with data })

/-- SIMD-0047 (`fd_sysvar_last_restart_slot_update`): publish the latest
hard-fork slot at or before this bank; write only when the value changes. -/
def updateLastRestartSlot (b : SlotBank) : SlotBank :=
  let want := (b.hardForks.filter (·.1 ≤ b.slot)).foldl (fun m f => max m f.1) 0
  let have? := (b.account Pubkey.sysvarLastRestartSlot).bind fun a => (LastRestartSlot.decode a.data).map (·.slot)
  if have? = some want then b else b.setSysvar Pubkey.sysvarLastRestartSlot (LastRestartSlot.encode ⟨want⟩)

/-- Firedancer `fd_runtime_block_sysvar_update_pre_execute` for a slot other
than genesis. -/
def prepare (b : SlotBank) : Option SlotBank := do
  let b ← b.deriveFeeRate.updateClock
  let b ← b.updateSlotHashes
  return b.updateLastRestartSlot

/-- Epoch processing publishes account and epoch fields, not the transaction
status cache, recent hash queue or the parent bank's account view. -/
def takeEpoch (b e : SlotBank) : SlotBank :=
  { b with changes := e.changes, lthash := e.lthash, capitalization := e.capitalization,
           rent := e.rent, features := e.features, epochInputs := e.epochInputs,
           epochStakes := e.epochStakes, leaderStakes := e.leaderStakes }

/-- Shared start of spec execution, checked replay and step-by-step diagnostics. -/
def prepareBlock (b : SlotBank) : BlockResult SlotBank := do
  let epoch ← (Epoch.prepare b).mapError .gap
  let some prepared := (b.takeEpoch epoch).prepare | throw (.failed .prepare)
  return prepared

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
  b.processed.any fun (h, hashes) => h = tx.recentBlockhash && hashes.contains tx.messageHash

/-- Firedancer `fd_txncache_insert`. -/
def recordProcessed (b : SlotBank) (tx : Txn) : SlotBank :=
  let h := tx.recentBlockhash
  { b with processed :=
      if b.processed.any (·.1 = h) then
         b.processed.map fun (g, hashes) => if g = h then (g, tx.messageHash :: hashes) else (g, hashes)
       else (h, [tx.messageHash]) :: b.processed }

def toBank (b : SlotBank) : Bank :=
  { features := b.features, slot := b.slot, sysvars := b.sysvars
    epochStakes := b.epochStakes
    blockhashQueue := b.blockhashQueue, account := b.account
    parentAccount := b.parentAccount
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

/-- Inclusion is atomic: only an includable outcome that fits in the slot
has a successor bank. An included instruction failure still pays fees. -/
def commit (b : SlotBank) (tx : Txn) (o : TxnOutcome) : Except BlockError SlotBank :=
  if o.stage = .rejected then .error .rejected
  else
    let writable := (List.range o.keys.size).filterMap fun i =>
      if o.writable.getD i false then o.keys[i]? else none
    match b.cost.tryAdd b.features b.slotParams writable (txnCost b.features tx o) with
    | some cost =>
      -- A transaction with a durable nonce is not recorded: its nonce
      -- cannot be used again.
      let b := { b.commitAccounts tx.numSignatures o with cost }
      .ok (if o.nonce.isNone then b.recordProcessed tx else b)
    | none => .error .costLimit

/-! ## Finalize -/

/-- `MAX_RECENT_BLOCKHASHES`: live entries of the blockhash queue. -/
def blockhashQueueMax : Nat := 301
/-- Firedancer `fd_sysvar_recent_hashes_update`: register the block's hash
and publish the newest hashes, newest first. -/
def updateRecentBlockhashes (b : SlotBank) (blockhash : ByteArray) : SlotBank :=
  let q := if b.blockhashQueue.size ≥ blockhashQueueMax then b.blockhashQueue.extract 1 b.blockhashQueue.size
    else b.blockhashQueue
  let q := q.push (blockhash, b.lamportsPerSignature)
  -- A blockhash that left the queue cannot be named any more; its part of
  -- the status cache goes with it.
  let b := { b with blockhashQueue := q
                    processed := b.processed.filter fun (h, _) => q.any (·.1 = h) }
  b.setSysvar Pubkey.sysvarRecentBlockhashes (RecentBlockhashes.ofQueue q)

/-- Mark this slot and clear any skipped slots. Preserve the account's other fields. -/
def slotHistoryAccount (b : SlotBank) : Option Account := do
  let fresh : Account := { emptyAccount with data := SlotHistory.fresh.encode, owner := Pubkey.sysvarOwner }
  let acc := (b.account Pubkey.sysvarSlotHistory).getD fresh
  guard (acc.owner == Pubkey.sysvarOwner)
  let history ← SlotHistory.decode acc.data
  return { acc with data := (← history.record b.slot).encode }

/-- Firedancer `fd_sysvar_slot_history_update`. -/
def updateSlotHistory (b : SlotBank) : Option SlotBank :=
  b.slotHistoryAccount.map fun a => b.putTracked Pubkey.sysvarSlotHistory (b.toppedUp a)

/-- The leader of the slot, from the leader schedule of its epoch. -/
def leader (b : SlotBank) : Option VoteStake :=
  Leaders.leaderAt b.leaderStakes b.epoch (b.slot - EpochSchedule.firstSlotOf b.epochSchedule b.epoch)

/-- SIMD-0085 (`fd_runtime_validate_fee_collector`): before SIMD-0232 the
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

/-- SIMD-0096 (`fd_runtime_settle_fees`): half of the signature fees is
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

/-- SIMD-0215 / SIMD-0223: hash the accounts lattice value into the bank
hash; there is no accounts delta hash. `fd_hashes_apply_hard_forks`: a
slot that crosses hard forks (parent slot < fork slot ≤ slot) also hashes in
how many restarts it crosses. -/
def bankHash (b : SlotBank) (blockhash : ByteArray) : ByteArray :=
  let h := Crypto.Sha256.hash
    (Crypto.Sha256.hash (b.parentBankHash ++ le 8 b.signatureCount ++ blockhash) ++ b.lthash)
  let crossed := (b.hardForks.foldl (init := 0) fun n (s, c) =>
    if b.parentSlot < s && s ≤ b.slot then n + c else n) % 2 ^ 64
  if crossed = 0 then h else Crypto.Sha256.hash (h ++ le 8 crossed)

/-- Firedancer `fd_runtime_block_execute_finalize` without a block footer.
Under SIMD-0175 there is no partitioned rent sweep at freeze, hence no
unchanged rent accounts to write back (SIMD-0183). -/
def finalize (b : SlotBank) (blockhash : ByteArray) : Option (SlotBank × ByteArray) := do
  let b := if b.slot ≠ 0 then b.updateRecentBlockhashes blockhash else b
  let b ← b.updateSlotHistory
  let b ← b.settleFees
  let b := b.burnIncinerator
  return (b, b.bankHash blockhash)

end SlotBank

end Svm
