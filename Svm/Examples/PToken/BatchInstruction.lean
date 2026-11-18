import Svm.Examples.PToken.TransferOrders
import Svm.Examples.PToken.OwnerTopLevel
import Svm.Examples.PToken.SelfBank

/-! One verified instruction in a batch. Instructions share the admitted
addresses and privileges. Their accounts and available funds come from the
current instruction boundary. -/
namespace Svm.Examples.PToken
open Ledger

/-- The actual instruction charge includes fresh heap setup for each invocation. -/
def TransferOrder.charge (heap : Nat) : TransferOrder → Nat
  | .transfer _ _ _ amount => heapCost heap + OwnerTransfer.units amount
  | .selfTransfer _ amount => heapCost heap + SelfPath.units amount

/-- The owner, signer, amount, physical endpoints and image are inputs to
the covered VM path. A positive distinct-account transfer draws its credit
bound from a tracked mint. -/
inductive CoveredTransfer (quantities : Pubkey → Option U64) (env : ExecEnv) (tx : Txn) (a : Admitted)
    (t : TxnCtx) (index : Nat) (ix : CompiledInstr) : TransferOrder → Prop where
  | owner (v : OwnerInvocation env t (tx.instrInfo a.writable ix) index)
      (funds : v.call.amount ≤ v.call.sourceBalance)
      (tracked : v.call.amount ≠ 0 → ∃ n, quantities v.call.mint = some n) :
      CoveredTransfer quantities env tx a t index ix (.transfer v.call.mint v.call.source.key v.call.destination.key v.call.amount)
  | selfTransfer (v : SelfInvocation env t (tx.instrInfo a.writable ix) index)
      (funds : v.call.amount ≤ v.call.balance) :
      CoveredTransfer quantities env tx a t index ix (.selfTransfer v.call.source.key v.call.amount)

/-- The source bytes name the signing authority of this wire request. The
source, authority and flags are resolved in the table seen by the instruction. -/
def TransferOrder.Authorized (order : TransferOrder) (tx : Txn) (a : Admitted) (t : TxnCtx)
    (index : Nat) (ix : CompiledInstr) : Prop :=
  let instr := tx.instrInfo a.writable ix
  let vm := t.bpfTopLevel instr index
  let (source, amount) := match order with
    | .transfer _ s _ n | .selfTransfer s n => (s, n)
  ∃ s auth : ResolvedAccount vm,
    instr.accounts[0]? = some s.arg ∧ instr.accounts[2]? = some auth.arg ∧ s.key = source ∧
    instr.data = transferData amount ∧ BytesAt s.account.data 32 auth.key.bytes ∧ tx.isSigner auth.arg.indexInTxn = true

theorem CoveredTransfer.authorized {quantities env tx a t index ix order}
    (covered : CoveredTransfer quantities env tx a t index ix order) : order.Authorized tx a t index ix := by
  cases covered with
  | owner v _ _ | selfTransfer v _ =>
    have signer := tx.instrInfo_signer a.writable ix (arg := v.call.authority.arg) (by simp [v.call.accounts])
    exact ⟨v.call.source, v.call.authority, by simp [v.call.accounts], by simp [v.call.accounts], rfl,
      v.call.instruction, v.call.ownerAt, signer.symm.trans v.signed⟩

namespace OwnerTransfer
variable {b : SlotBank} {tx : Txn} {a : Admitted} {t : TxnCtx} {ix : CompiledInstr}
    {call : OwnerTransfer t (tx.instrInfo a.writable ix)}

private theorem writableSlots (call : OwnerTransfer t (tx.instrInfo a.writable ix)) (keys : t.keys = a.keys) :
    a.WritableSlot call.source.arg.indexInTxn call.source.key ∧
    a.WritableSlot call.destination.arg.indexInTxn call.destination.key :=
  ⟨Admitted.writableSlot keys tx ix call.source (by simp [call.accounts]) call.sourceToken.writable,
   Admitted.writableSlot keys tx ix call.destination (by simp [call.accounts]) call.destToken.writable⟩

/-- The byte and amount receipt applies at the resolved bank addresses,
using the table left by all preceding instructions. -/
theorem Receipt.view {after : Array Account} (h : call.Receipt after) (keys : t.keys = a.keys)
    (unique : a.keys.toList.Nodup) :
    TransferEffect (a.programView b call.program t.accounts) (a.programView b call.program after)
      call.program call.mint call.source.key call.destination.key call.amount.toNat := by
  obtain ⟨s, d⟩ := call.writableSlots keys
  obtain ⟨sd, source, sf, debit⟩ := h.source
  obtain ⟨dd, dest, df, credit⟩ := h.destination
  refine ⟨call.distinct,
    ⟨_, sd, s.programView unique call.source.accountAt call.sourceToken.owned,
      s.programView unique source call.sourceToken.owned, call.sourceToken.tokenAccount, sf, debit⟩,
    ⟨_, dd, d.programView unique call.destination.accountAt call.destToken.owned,
      d.programView unique dest call.destToken.owned, call.destToken.tokenAccount, df, credit⟩, ?_⟩
  intro key sk dk
  apply Admitted.programView_congr_at unique
  intro i slot _
  exact h.other i (fun eq => sk (Option.some.inj (s.named.symm.trans (eq ▸ slot))))
    (fun eq => dk (Option.some.inj (d.named.symm.trans (eq ▸ slot))))

private theorem pairBound (call : OwnerTransfer t (tx.instrInfo a.writable ix)) (keys : t.keys = a.keys)
    (unique : a.keys.toList.Nodup) {inventory : Array Pubkey}
    (complete : SupplyAccounted (a.programView b call.program t.accounts) call.program call.mint inventory) :
    call.sourceBalance.toNat + call.destBalance.toNat < 2^64 := by
  obtain ⟨s, d⟩ := call.writableSlots keys
  have src := s.programView (b := b) unique call.source.accountAt call.sourceToken.owned
  have dst := d.programView (b := b) unique call.destination.accountAt call.destToken.owned
  simpa only [balanceAt, src, dst, Option.map_some, Option.getD_some, holding,
    call.sourceToken.tokenAccount.mintOf, call.destToken.tokenAccount.mintOf, ite_true] using complete.pair_bound call.distinct

end OwnerTransfer

/-- Postcondition used at the next instruction boundary. -/
structure TransferStep (b : SlotBank) (a : Admitted) (t : TxnCtx) (instr : InstrInfo) (index : Nat)
    (order : TransferOrder) (out : InstrOutcome) (remaining : Nat) : Prop where
  ok : out.result = .ok ()
  modeled : out.unmodelled = none
  cost : out.cu = remaining
  context : out.txn = {t.beginTopLevel instr index with accounts := out.txn.accounts, returnData := {}, stack := []}
  effect : order.Effect (a.programView b Pubkey.tokenProgram t.accounts) (a.programView b Pubkey.tokenProgram out.txn.accounts)

theorem CoveredTransfer.execute {b : SlotBank} {tx : Txn} {a : Admitted} {env : ExecEnv}
    {t : TxnCtx} {index : Nat} {ix : CompiledInstr} {order : TransferOrder} {quantities : Pubkey → Option U64}
    (covered : CoveredTransfer quantities env tx a t index ix order) (admitted : admitTxn b.toBank tx = .ok a)
    (keys : t.keys = a.keys) (empty : t.stack = []) (room : t.trace.size < maxInstructionTraceLength)
    (budget : t.resizeDelta ≤ maxAccountDataAllocsPerTxn) (cu : Nat) (fuel : order.charge env.heapSize ≤ cu)
    (initial : AccountedMints (a.programView b Pubkey.tokenProgram t.accounts) quantities) :
    TransferStep b a t (tx.instrInfo a.writable ix) index order (executeTopLevel env t (tx.instrInfo a.writable ix) cu index)
      (cu - order.charge env.heapSize) := by
  let instr := tx.instrInfo a.writable ix
  have marked := a.programView_mark admitted keys instr index Pubkey.tokenProgram
  dsimp only [instr] at marked
  have vmKeys := (t.bpfTopLevel_keys instr index).trans keys
  cases covered with
  | owner v funds tracked =>
    have pair (pos : v.call.amount ≠ 0) : v.call.sourceBalance.toNat + v.call.destBalance.toNat < 2^64 := by
      obtain ⟨n, named⟩ := tracked pos
      obtain ⟨inventory, complete⟩ := (initial _ n named).2
      apply v.call.pairBound (b := b) vmKeys (admitted_keys_nodup admitted) (inventory := inventory)
      simpa only [v.token, marked] using complete
    have out := v.run cu empty room fuel budget funds pair
    have effect := out.accounts.view (b := b) vmKeys (admitted_keys_nodup admitted)
    rw [v.token] at effect
    refine ⟨out.ok, out.modeled, ?_, out.context, ?_⟩
    · simpa only [TransferOrder.charge, Nat.sub_add_eq] using out.cost
    · change TransferEffect _ _ _ _ _ _ _
      rw [← marked]
      exact effect
  | selfTransfer v funds =>
    have out := v.call.topLevel env v.image cu empty room v.selected v.flat v.code v.heap fuel v.signed funds
    rw [out]
    refine ⟨rfl, rfl, ?_, ?_, marked⟩
    · simp only [TransferOrder.charge, Nat.sub_add_eq]
    · exact congrArg (fun x : TxnCtx => {x with stack := []}) (t.bpfTopLevel_context instr index)

end Svm.Examples.PToken
