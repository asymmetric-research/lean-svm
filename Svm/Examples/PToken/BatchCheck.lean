import Svm.Examples.PToken.BatchBank

/-! Construct transfer coverage directly from a bank, a transaction, and the
expected orders. All tests concern instruction inputs and the selected program.
The resulting proof is consumed by the same symbolic execution theorem. -/
namespace Svm.Examples.PToken
open Ledger

private def evidence (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

private instance (acct : Account) : Decidable (AlignedOutput.AccountFits acct) := by
  unfold AlignedOutput.AccountFits
  infer_instance

private instance : DecidableEq SerializeCfg := by
  intro a b
  obtain ⟨x, y, z⟩ := a
  obtain ⟨u, v, w⟩ := b
  exact decidable_of_iff (x = u ∧ y = v ∧ z = w) (by simp)

private structure TransferArguments (t : TxnCtx) (instr : InstrInfo) (amount : U64) where
  s : ResolvedAccount t
  d : ResolvedAccount t
  authority : ResolvedAccount t
  args : instr.accounts = #[s.arg, d.arg, authority.arg]
  program : t.programKey? instr = some Pubkey.tokenProgram
  limit : t.keys.size ≤ 256
  wire : instr.data = transferData amount
  owner : BytesAt s.account.data 32 authority.key.bytes
  single : authority.account.data.size ≠ 355
  fits : AlignedOutput.AccountFits authority.account
  signed : authority.arg.isSigner = true

private def transferArguments? (t : TxnCtx) (instr : InstrInfo) (amount : U64) :
    Option (TransferArguments t instr amount) :=
  match args : instr.accounts.toList with
  | [sa, da, aa] => do
    let ⟨s, hs⟩ ← ResolvedAccount.resolve? t sa
    let ⟨d, hd⟩ ← ResolvedAccount.resolve? t da
    let ⟨auth, ha⟩ ← ResolvedAccount.resolve? t aa
    let ⟨common⟩ ← evidence (t.programKey? instr = some Pubkey.tokenProgram ∧ t.keys.size ≤ 256 ∧
      instr.data = transferData amount ∧ BytesAt s.account.data 32 auth.key.bytes ∧
      auth.account.data.size ≠ 355 ∧ AlignedOutput.AccountFits auth.account ∧ auth.arg.isSigner = true)
    let ⟨program, limit, wire, owner, single, fits, signed⟩ := common
    return { s, d, authority := auth, program, limit, wire, owner, single, fits, signed
             args := by simpa [hs, hd, ha] using congrArg List.toArray args }
  | _ => none

private def tokenFields? {t : TxnCtx} (arg : ResolvedAccount t) (mint : Pubkey) :
    Option (PLift (TokenFields arg mint Pubkey.tokenProgram)) := do
  let ⟨h⟩ ← evidence (arg.account.data.size = FlatTransfer.tokenAccountSize ∧ loadLE64 arg.account.data 108 1 = 1 ∧
    BytesAt arg.account.data 0 mint.bytes ∧ arg.arg.isWritable = true ∧ arg.account.owner = Pubkey.tokenProgram ∧
    arg.account.lamports < 2^64)
  return ⟨by obtain ⟨len, state, id, write, owner, funds⟩ := h; exact ⟨len, state, id, write, owner, funds⟩⟩

private structure TransferInput (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (index : Nat) (amount : U64)
    extends TransferArguments (t.bpfTopLevel instr index) instr amount where
  image : ReadyProgram
  selected : env.bpfTarget? (t.topLevelContext instr index) instr = some (image, false)
  flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg
  heap : env.heapSize ≤ heapMax

private def transferInput? (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (index : Nat) (amount : U64) :
    Option (TransferInput env t instr index amount) := do
  let args ← transferArguments? (t.bpfTopLevel instr index) instr amount
  let ⟨flat⟩ ← evidence (SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg)
  let ⟨heap⟩ ← evidence (env.heapSize ≤ heapMax)
  match selected : env.bpfTarget? (t.topLevelContext instr index) instr with
  | some (image, false) => return ⟨args, image, selected, flat, heap⟩
  | _ => none

private def checkOwner? {quantities : Pubkey → Option U64} {env : ExecEnv} {tx : Txn} {a : Admitted}
    {t : TxnCtx} {index : Nat} {ix : CompiledInstr} (mint source destination : Pubkey) (amount : U64)
    (args : TransferInput env t (tx.instrInfo a.writable ix) index amount) :
    Option (PLift (CoveredTransfer quantities env tx a t index ix (.transfer mint source destination amount))) := do
  let ⟨src⟩ ← tokenFields? args.s mint
  let ⟨dst⟩ ← tokenFields? args.d mint
  let ⟨code⟩ ← evidence (OwnerCode.Matches args.image.program)
  let ⟨path⟩ ← evidence (args.s.key = source ∧ args.d.key = destination ∧ args.s.key ≠ args.d.key ∧
    args.s.arg.indexInTxn ≠ args.authority.arg.indexInTxn ∧ args.d.arg.indexInTxn ≠ args.authority.arg.indexInTxn ∧
    loadLE64 args.s.account.data 72 1 = 0 ∧ loadLE args.s.account.data 109 1 = 0 ∧
    amount ≤ readU64LE args.s.account.data FlatTransfer.amountOffset ∧ (amount = 0 ∨ (quantities mint).isSome))
  return ⟨by
    obtain ⟨sKey, dKey, distinct, sa, da, delegate, native, funds, tracked⟩ := path
    let call : OwnerTransfer (t.bpfTopLevel (tx.instrInfo a.writable ix) index) (tx.instrInfo a.writable ix) :=
      { source := args.s, destination := args.d, authority := args.authority, program := Pubkey.tokenProgram
        mint, amount, accounts := args.args, programKey := args.program, keyLimit := args.limit, instruction := args.wire
        distinct, sourceFresh := sa, destFresh := da, sourceToken := src, destToken := dst, ownerAt := args.owner
        noDelegate := delegate, nonNative := native, singleOwner := args.single, authorityFits := args.fits }
    let v : OwnerInvocation env t (tx.instrInfo a.writable ix) index :=
      ⟨call, args.image, args.selected, code, args.flat, args.heap, rfl, args.signed⟩
    have seen : amount ≠ 0 → ∃ n, quantities mint = some n := fun pos =>
      Option.isSome_iff_exists.mp (tracked.resolve_left pos)
    subst source destination
    exact CoveredTransfer.owner v funds seen⟩

private def checkSelf? {quantities : Pubkey → Option U64} {env : ExecEnv} {tx : Txn} {a : Admitted}
    {t : TxnCtx} {index : Nat} {ix : CompiledInstr} (key : Pubkey) (amount : U64)
    (args : TransferInput env t (tx.instrInfo a.writable ix) index amount) :
    Option (PLift (CoveredTransfer quantities env tx a t index ix (.selfTransfer key amount))) := do
  let ⟨code⟩ ← evidence (SelfCode.Matches args.image.program)
  let ⟨path⟩ ← evidence (args.s.key = key ∧ args.s.arg.indexInTxn = args.d.arg.indexInTxn ∧
    args.s.arg.indexInTxn ≠ args.authority.arg.indexInTxn ∧ args.s.account.data.size = FlatTransfer.tokenAccountSize ∧
    loadLE64 args.s.account.data 108 1 = 1 ∧ args.s.account.owner = Pubkey.tokenProgram ∧
    loadLE64 args.s.account.data 72 1 ≠ 1 ∧ args.s.account.lamports < 2^64 ∧
    amount ≤ readU64LE args.s.account.data FlatTransfer.amountOffset)
  return ⟨by
    obtain ⟨sKey, same, fresh, len, state, owned, delegate, funded, funds⟩ := path
    let call : SelfTransfer (t.bpfTopLevel (tx.instrInfo a.writable ix) index) (tx.instrInfo a.writable ix) :=
      { source := args.s, destination := args.d, authority := args.authority, amount, accounts := args.args
        program := args.program, keyLimit := args.limit, instruction := args.wire, same, fresh
        sourceSize := len, initialized := state, owned, ownerAt := args.owner, noDelegate := delegate
        singleOwner := args.single, sourceLamports := funded, authorityFits := args.fits }
    let v : SelfInvocation env t (tx.instrInfo a.writable ix) index :=
      ⟨call, args.image, args.selected, code, args.flat, args.heap, args.signed⟩
    subst key
    exact CoveredTransfer.selfTransfer v funds⟩

private def coveredTransfer? (quantities : Pubkey → Option U64) (env : ExecEnv) (tx : Txn) (a : Admitted)
    (t : TxnCtx) (index : Nat) (ix : CompiledInstr) :
    (order : TransferOrder) → Option (PLift (CoveredTransfer quantities env tx a t index ix order))
  | .transfer mint s d n => do
    let input ← transferInput? env t (tx.instrInfo a.writable ix) index n
    checkOwner? mint s d n input
  | .selfTransfer k n => do
    let input ← transferInput? env t (tx.instrInfo a.writable ix) index n
    checkSelf? k n input

/-- The checker obtains the starting balance from fee validation, so it
can build coverage without running the complete transaction for a receipt. -/
structure CheckedTransferBatch (b : SlotBank) (tx : Txn) (quantities : Pubkey → Option U64) (orders : List TransferOrder) where
  admitted : Admitted
  admission : admitTxn b.toBank tx = .ok admitted
  feeBalance : Nat
  paid : admitted.feeBalance b.toBank tx = .ok feeBalance
  calls : TransferBatchCall b tx admitted feeBalance quantities orders

theorem CheckedTransferBatch.on_success {b : SlotBank} {tx : Txn} {quantities : Pubkey → Option U64} {orders : List TransferOrder}
    (cert : CheckedTransferBatch b tx quantities orders) {o : TxnOutcome} (run : executeTxn b.toBank tx = o)
    (ok : o.error = none) : TransferBatchCall b tx cert.admitted o.feePayerLamports quantities orders := by
  obtain ⟨a, had, success⟩ := executeTxn_success run ok
  have same : a = cert.admitted := Except.ok.inj (had.symm.trans cert.admission)
  have fee := success.paid
  rw [same] at fee
  rw [Except.ok.inj (fee.symm.trans cert.paid)]
  exact cert.calls

/-- Check the proposed orders against admission, wire data, source owners,
signers, writable slots, account data, and the loader-selected instruction
words. Input balances for later orders come from actual earlier executions.
The bank-wide initial supply invariant is supplied separately. -/
def checkTransferBatch (b : SlotBank) (tx : Txn) (quantities : Pubkey → Option U64) (orders : List TransferOrder) :
    Option (CheckedTransferBatch b tx quantities orders) := do
  match admitted : admitTxn b.toBank tx with
  | .error _ => none
  | .ok a =>
    let ⟨len⟩ ← evidence (orders.length = tx.instrs.size)
    let ⟨room⟩ ← evidence (orders.length ≤ maxInstructionTraceLength)
    let ⟨fuel⟩ ← evidence (TransferOrder.totalCharge a.budget.heapSize orders ≤ a.budget.unitLimit)
    match paid : a.feeBalance b.toBank tx with
    | .error _ => none
    | .ok fee =>
      let start := a.instructionContext tx fee
      let env := a.executionEnv b.toBank start.accounts
      let ⟨steps⟩ ← EveryInstruction.check? env tx a.writable
        (condition := fun t _ i ix => ∃ order, orders[i]? = some order ∧ CoveredTransfer quantities env tx a t i ix order)
        (fun t _ i ix => do
          match atIndex : orders[i]? with
          | none => none
          | some order =>
            let ⟨covered⟩ ← coveredTransfer? quantities env tx a t i ix order
            return ⟨⟨order, atIndex, covered⟩⟩)
        start a.budget.unitLimit 0 tx.instrs.size
      return ⟨a, admitted, fee, paid, len, room, fuel, steps⟩

/-- An accepted check is sufficient to apply the bank theorem without
constructing any instruction or loader witnesses by hand. -/
theorem checkTransferBatch_sound {b : SlotBank} {tx : Txn} {quantities : Pubkey → Option U64} {orders : List TransferOrder}
    (checked : (checkTransferBatch b tx quantities orders).isSome = true)
    (live : b.Live) (initial : BalancesAccounted b quantities)
    {next : SlotBank} (hc : b.commit tx (executeTxn b.toBank tx) = .ok next) :
    let o := executeTxn b.toBank tx
    let before := b.programAccounts Pubkey.tokenProgram
    let after := next.programAccounts Pubkey.tokenProgram
    match o.error with
    | none => TransferBatch before orders after
    | some _ => after = before := by
  obtain ⟨cert, _⟩ := Option.isSome_iff_exists.mp checked
  dsimp only
  rw [SlotBank.commit_ok_programAccounts hc]
  cases err : (executeTxn b.toBank tx).error with
  | none => exact ((cert.on_success rfl err).committed cert.admission rfl err live initial).2.2
  | some _ => exact failed_txn_accounts b tx (by simp [err])

end Svm.Examples.PToken
