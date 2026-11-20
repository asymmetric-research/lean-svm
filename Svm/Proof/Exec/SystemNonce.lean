import Svm.Proof.Exec.System

/-!
# What a successful `AdvanceNonceAccount` leaves

`advanceNonce_ok`: if the system program's nonce advance succeeds, the
first account of the instruction holds, over the start of its data, a
current nonce state with the durable nonce of the newest blockhash; nothing
else changed.
-/

namespace Svm
namespace System

open Bincode

section
variable {Q : TxnCtx × InstrInfo → Prop} {β : Type} {s : TxnCtx × InstrInfo}

/-- A successful nonce state write: the account, with the state over the
start of its data. -/
@[inv] theorem setNonceState_ok (i : Nat) (ns : NonceState)
    (hq : ∀ idx a, s.1.instrAcct? s.2 i = some (idx, a) → ns.encode.size ≤ a.data.size →
      Q (s.1.setAccount idx { a with data := ns.encode.copySlice 0 a.data 0 ns.encode.size }, s.2)) :
    OkAt Q s (setNonceState i ns) := by
  unfold setNonceState lift
  simp only [bind_assoc]
  apply txn_bind_ok
  apply instr_bind_ok
  cases hc : s.1.canDataBeChanged s.2 i with
  | error e => simp only [Except.map]; exact OkAt.throw_bind
  | ok u =>
    simp only [Except.map]
    apply setTxn_same_ok
    apply acctAt_bind_ok
    intro idx0 a ha0
    split
    · exact OkAt.throw_bind
    · rename_i hsz
      apply txn_bind_ok
      apply instr_bind_ok
      split
      · rename_i idx cur ha
        apply txn_bind_ok
        unfold setTxn
        apply OkAt.modify
        rw [ha0] at ha
        cases ha
        exact hq idx0 a ha0 (Nat.le_of_not_lt hsz)
      · exact OkAt.throw _

end

/-- A successful nonce advance writes a current nonce state with the
durable nonce of the newest blockhash over the first account's data. -/
theorem advanceNonce_ok (env : Env) {s : TxnCtx × InstrInfo} {Q : TxnCtx × InstrInfo → Prop}
    (hq : ∀ idx a auth lps, s.1.instrAcct? s.2 0 = some (idx, a) →
      let st : NonceState := { version := 1, data := some (auth, durableNonce env.lastBlockhash.1, lps) }
      st.encode.size ≤ a.data.size →
      Q (s.1.setAccount idx { a with data := st.encode.copySlice 0 a.data 0 st.encode.size }, s.2)) :
    OkAt Q s (advanceNonce env) := by
  unfold advanceNonce
  inv_auto
  rename_i auth _ _ _ _ _ _ bh lps heq _ idx a ha hsz
  have hbh : env.lastBlockhash.1 = bh := by rw [heq]
  have := hq idx a auth lps ha
  rw [hbh] at this
  exact this hsz

/-- The instruction data of a nonce advance. -/
theorem decode_advance {data : ByteArray} (hsz : 4 ≤ data.size) (htag : loadLE data 0 4 = 4) :
    decode data = some .advanceNonceAccount := by
  unfold decode
  have hp : 4 ≤ packetDataSize := by decide
  have hsz' : 4 ≤ (data.extract 0 packetDataSize).size := by
    rw [ByteArray.size_extract]; omega
  have h1 : ({ b := data.extract 0 packetDataSize } : Rd).u32
      = some (4, { b := data.extract 0 packetDataSize, pos := 4 }) := by
    unfold Rd.u32 Rd.take
    have : ¬ (0 + 4 > (data.extract 0 packetDataSize).size) := by omega
    simp only [this, ite_false, Option.map_some, Nat.zero_add]
    rw [loadLE_extract _ _ _ _ _ (by simp only [ByteArray.size_extract] at hsz' ⊢; omega),
      loadLE_extract _ _ _ _ _ (by omega)]
    simp [htag]
  simp only [bind, h1, Option.bind_some, pure]

/-- A successful system instruction with the data of a nonce advance. -/
theorem execute_advance_ok (env : Env) {data : ByteArray} (hsz : 4 ≤ data.size)
    (htag : loadLE data 0 4 = 4) {s : TxnCtx × InstrInfo} {Q : TxnCtx × InstrInfo → Prop}
    (hq : ∀ idx a auth lps, s.1.instrAcct? s.2 0 = some (idx, a) →
      let st : NonceState := { version := 1, data := some (auth, durableNonce env.lastBlockhash.1, lps) }
      st.encode.size ≤ a.data.size →
      Q (s.1.setAccount idx { a with data := st.encode.copySlice 0 a.data 0 st.encode.size }, s.2)) :
    OkAt Q s (execute env data) := by
  unfold execute
  simp only [decode_advance hsz htag]
  exact OkAt.pure_bind (advanceNonce_ok env hq)


end System
end Svm
