import Svm.Examples.PToken.OwnerTransfer
import Svm.Examples.PToken.Ledger

/-! Connect the pinned transfer's actual writeback to per-mint totals over the
transaction's entire account table. No caller supplies a guessed remainder. -/
namespace Svm.Examples.PToken
open FlatTransfer

theorem TokenFields.tokenAccount {t : TxnCtx} {arg : ResolvedAccount t} {mint program : Pubkey}
    (h : TokenFields arg mint program) : Ledger.TokenAccount arg.account program mint := by
  refine ⟨h.owned, h.length, Or.inl ?_, h.mintAt⟩
  rw [← loadLE64_toNat _ _ 1 (by decide), h.initialized]
  rfl

namespace OwnerTransfer
variable {t : TxnCtx} {instr : InstrInfo} {call : OwnerTransfer t instr}

/-- Recover both account-relative byte frames from the serialization that the
VM actually used. -/
theorem Effect.account_frames {sr : Serialized} {out : ByteArray} {final : TxnCtx} {delta : Int}
    (e : call.Effect sr out final delta) (serialized : serializeParameters AlignedInput.flatCfg t instr false = .ok sr) :
    ByteFrame call.source.account.data (out.extract sourceDataOffset (sourceDataOffset+tokenAccountSize))
      (ByteFrame.span amountOffset 8) ∧
    ByteFrame call.destination.account.data (out.extract destDataOffset (destDataOffset+tokenAccountSize))
      (ByteFrame.span amountOffset 8) := by
  obtain ⟨sr', ok, layout⟩ := AlignedInput.serialize_three instr call.source call.destination call.authority
    call.accounts call.keyLimit call.programKey
  obtain rfl := Except.ok.inj (serialized.symm.trans ok)
  have dst := layout.destination
  have next : AlignedInput.nextRecord 8 call.source.account.data.size = 10512 := by rw [call.sourceToken.length]; decide
  rw [ite_eq_right (call.source.index_ne_of_key_ne call.destination call.distinct), next] at dst
  exact e.bytes.account_frames layout.source.data dst.data call.sourceToken.length call.destToken.length

/-- The actual result of writeback preserves every mint's total, including
mints other than the transferred mint. -/
theorem Effect.totals {sr : Serialized} {out : ByteArray} {final : TxnCtx} {delta : Int}
    (e : call.Effect sr out final delta) (serialized : serializeParameters AlignedInput.flatCfg t instr false = .ok sr)
    (mint : Pubkey) : Ledger.total call.program mint final.accounts = Ledger.total call.program mint t.accounts := by
  obtain ⟨sframe, dframe⟩ := e.account_frames serialized
  obtain ⟨src, dst, srcAt, dstAt, _, _, sum⟩ := e.balances
  have srcEq := Option.some.inj (srcAt.symm.trans e.accounts.source)
  have dstEq := Option.some.inj (dstAt.symm.trans e.accounts.destination)
  subst src dst
  have s := call.sourceToken.tokenAccount
  have d := call.destToken.tokenAccount
  have newS := s.after_amount sframe
  have newD := d.after_amount dframe
  have change := AccountTable.total_after_two (Ledger.holding call.program mint)
    (call.source.index_ne_of_key_ne call.destination call.distinct) call.source.accountAt call.destination.accountAt
    e.accounts.source e.accounts.destination e.accounts.other
  change AccountTable.total _ _ = AccountTable.total _ _
  by_cases same : call.mint = mint
  · simp only [Ledger.holding, s.mintOf, d.mintOf, newS.mintOf, newD.mintOf, same, ite_true] at change
    rw [sum] at change
    exact Nat.add_right_cancel change
  · simp only [Ledger.holding, s.mintOf, d.mintOf, newS.mintOf, newD.mintOf, Option.some.injEq, same,
      ite_false, Nat.add_zero] at change
    exact change

/-- The account-level receipt of a transfer. At each endpoint only the eight
amount bytes may differ. Every other account is preserved in full. -/
structure Receipt (call : OwnerTransfer t instr) (after : Array Account) : Prop where
  source : ∃ data, after[call.source.arg.indexInTxn]? = some {call.source.account with data} ∧
    ByteFrame call.source.account.data data (ByteFrame.span amountOffset 8) ∧
    (readU64LE data amountOffset).toNat + call.amount.toNat = call.sourceBalance.toNat
  destination : ∃ data, after[call.destination.arg.indexInTxn]? = some {call.destination.account with data} ∧
    ByteFrame call.destination.account.data data (ByteFrame.span amountOffset 8) ∧
    (readU64LE data amountOffset).toNat = call.destBalance.toNat + call.amount.toNat
  other : ∀ i, call.source.arg.indexInTxn ≠ i → call.destination.arg.indexInTxn ≠ i → after[i]? = t.accounts[i]?

theorem receipt_zero (call : OwnerTransfer t instr) (zero : call.amount = 0) : call.Receipt t.accounts :=
  ⟨⟨_, call.source.accountAt, ByteFrame.refl .., by simp [zero]⟩,
   ⟨_, call.destination.accountAt, ByteFrame.refl .., by simp [zero]⟩, fun _ _ _ => rfl⟩

theorem Effect.receipt {sr : Serialized} {out : ByteArray} {final : TxnCtx} {delta : Int}
    (e : call.Effect sr out final delta) (serialized : serializeParameters AlignedInput.flatCfg t instr false = .ok sr) :
    call.Receipt final.accounts := by
  obtain ⟨sframe, dframe⟩ := e.account_frames serialized
  obtain ⟨src, dst, srcAt, dstAt, debit, credit, _⟩ := e.balances
  obtain rfl := Option.some.inj (srcAt.symm.trans e.accounts.source)
  obtain rfl := Option.some.inj (dstAt.symm.trans e.accounts.destination)
  exact ⟨⟨_, e.accounts.source, sframe, debit⟩, ⟨_, e.accounts.destination, dframe, credit⟩, e.accounts.other⟩

/-- Holds whenever the balances of the transaction's accounts for this mint
fit in its 64-bit supply. The remainder is determined by the other slots. -/
theorem supply_of_total (call : OwnerTransfer t instr)
    (cap : Ledger.total call.program call.mint t.accounts < 2^64) :
    ∃ supply rest, SupplyInvariant call.sourceBalance call.destBalance supply rest := by
  let held := Ledger.total call.program call.mint t.accounts
  have covers := AccountTable.pair_le_total (Ledger.holding call.program call.mint)
    (call.source.index_ne_of_key_ne call.destination call.distinct) call.source.accountAt call.destination.accountAt
  simp only [Ledger.holding, call.sourceToken.tokenAccount.mintOf, call.destToken.tokenAccount.mintOf, ite_true] at covers
  change call.sourceBalance.toNat + call.destBalance.toNat ≤ held at covers
  refine ⟨UInt64.ofNat held, held - (call.sourceBalance.toNat + call.destBalance.toNat), ?_⟩
  unfold SupplyInvariant
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt cap]
  omega

theorem execute_conserves (call : OwnerTransfer t instr) (invoke : Invoker) (env : ExecEnv)
    (rp : ReadyProgram) (cu : Nat) (flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg)
    (code : OwnerCode.Matches rp.program) (heap : env.heapSize ≤ heapMax)
    (fuel : heapCost env.heapSize+76 ≤ cu) (budget : t.resizeDelta ≤ maxAccountDataAllocsPerTxn)
    (signed : call.authority.arg.isSigner = true) (positive : call.amount ≠ 0) (enough : call.amount ≤ call.sourceBalance)
    (cap : Ledger.total call.program call.mint t.accounts < 2^64) :
    let result := bpfExecute invoke env t instr cu rp false
    result.result = .ok () ∧ result.cu = cu-heapCost env.heapSize-76 ∧ result.unmodelled = none ∧
      ∀ mint, Ledger.total call.program mint result.txn.accounts = Ledger.total call.program mint t.accounts := by
  obtain ⟨_, _, inv⟩ := call.supply_of_total cap
  obtain ⟨ok, cost, modelled, _, _, serialized, effect⟩ :=
    call.execute invoke env rp cu flat code heap fuel budget signed positive enough inv
  exact ⟨ok, cost, modelled, effect.totals serialized⟩

end OwnerTransfer
end Svm.Examples.PToken
