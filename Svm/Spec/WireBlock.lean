import Svm.Spec.Txn.Wire
import Svm.Spec.Chain

/-! Wire admission precedes bank preparation. The indexed batch retains the
correspondence between each input packet and its executed message: there is
no constructor that can omit, insert or reorder transactions for fixed inputs. -/

namespace Svm
namespace Wire

inductive VerifiedPackets : List ByteArray → Type where
  | nil : VerifiedPackets []
  | cons {raw rest} (v : VerifiedTxn raw) (vs : VerifiedPackets rest) : VerifiedPackets (raw :: rest)

def VerifiedPackets.signed : {rs : List ByteArray} → VerifiedPackets rs → List Signed
  | _, .nil => []
  | _, .cons v vs => v.toSigned :: vs.signed

def VerifiedPackets.txns {rs} (vs : VerifiedPackets rs) := vs.signed.map Signed.txn

theorem VerifiedPackets.at_packet {rs} (vs : VerifiedPackets rs) (i : Nat) {raw}
    (h : rs[i]? = some raw) :
    ∃ v : VerifiedTxn raw, verify raw = .ok v ∧ vs.txns[i]? = some v.txn := by
  induction vs generalizing i with
  | nil => simp at h
  | cons v vs ih =>
    cases i with
    | zero =>
      simp at h
      subst raw
      exact ⟨v, v.verify_eq, rfl⟩
    | succ i => exact ih i h

structure AdmissionError where
  index : Nat
  cause : Error
  deriving DecidableEq, Repr

def verifyPackets : (rs : List ByteArray) → (start : Nat := 0) →
    Except AdmissionError (VerifiedPackets rs)
  | [], _ => .ok .nil
  | raw :: rest, i => do
    let v ← (verify raw).mapError (⟨i, ·⟩)
    return .cons v (← verifyPackets rest (i + 1))

theorem VerifiedPackets.verifyPackets_eq {rs} (vs : VerifiedPackets rs) (start : Nat) :
    verifyPackets rs start = .ok vs := by
  induction vs generalizing start with
  | nil => rfl
  | cons v vs ih => simp [verifyPackets, v.verify_eq, ih, Except.mapError, bind, Except.bind, pure, Except.pure]

end Wire

/-- Input after ledger reconstruction. Chained-shred selection (SIMD-0313),
32+32 FEC sets (SIMD-0317), parent handover markers (SIMD-0337) and chained
block-ID validation (SIMD-0340) belong upstream of these signed packets.
`blockhash` is the supplied PoH hash; it is not a shred Merkle root. -/
structure WireBlock where
  packets : List ByteArray
  blockhash : ByteArray
  footer : Option Footer := none

inductive WireBlockError where
  | admission (failure : Wire.AdmissionError)
  | execution (failure : BlockError)
  | gap (reason : Gap)
  deriving DecidableEq, Repr

def WireBlockError.ofExecution : Halt BlockError → WireBlockError
  | .failed e => .execution e
  | .gap g => .gap g

def executeVerifiedBlock {rs} (bank : SlotBank) (vs : Wire.VerifiedPackets rs)
    (blockhash : ByteArray) (footer : Option Footer) :=
  executeBlock bank ⟨vs.txns, blockhash, footer⟩

def executeWireBlock (bank : SlotBank) (blk : WireBlock) : Except WireBlockError BlockOutcome := do
  let vs ← (Wire.verifyPackets blk.packets).mapError .admission
  (executeVerifiedBlock bank vs blk.blockhash blk.footer).mapError .ofExecution

/-- Admission and execution may be performed in two phases (e.g. to compare
the authenticated messages to a dump), without a second signature check. -/
theorem executeWireBlock_of_verified {bank blk vs} (h : Wire.verifyPackets blk.packets = .ok vs) :
    executeWireBlock bank blk =
      (executeVerifiedBlock bank vs blk.blockhash blk.footer).mapError .ofExecution := by
  simp [executeWireBlock, h, Except.mapError, bind, Except.bind]

/-- Success is execution of exactly the authenticated projection. At each
position `at_packet` supplies the witness for `signer_verified` and `hash_eq`. -/
theorem executeWireBlock_sound {bank blk o} (h : executeWireBlock bank blk = .ok o) :
    ∃ vs : Wire.VerifiedPackets blk.packets,
      Wire.verifyPackets blk.packets = .ok vs ∧
      executeBlock bank ⟨vs.txns, blk.blockhash, blk.footer⟩ = .ok o := by
  cases hv : Wire.verifyPackets blk.packets with
  | error e => simp [executeWireBlock, hv, Except.mapError, bind, Except.bind] at h
  | ok vs =>
    refine ⟨vs, rfl, ?_⟩
    rw [executeWireBlock_of_verified hv] at h
    cases he : executeVerifiedBlock bank vs blk.blockhash blk.footer <;> simp_all [Except.mapError, executeVerifiedBlock]

/-- A consumer of a successful replay can recover the signed slice, status-cache
key, and authorization of *each required signer* of the transaction at `i`. -/
theorem executeWireBlock_packet {bank blk o} (h : executeWireBlock bank blk = .ok o)
    (i : Nat) {raw} (hi : blk.packets[i]? = some raw) :
    ∃ (txns : List Txn) (v : Wire.VerifiedTxn raw),
      executeBlock bank ⟨txns, blk.blockhash, blk.footer⟩ = .ok o ∧
      Wire.verify raw = .ok v ∧ txns[i]? = some v.txn ∧
      v.txn.messageHash = messageHash v.message ∧
      ∀ j, v.txn.isSigner j = true → ∃ sig key,
        v.signatures[j]? = some sig ∧ v.txn.staticKeys[j]? = some key ∧
        Wire.verifySignature v.message sig key.bytes = true := by
  obtain ⟨vs, _, he⟩ := executeWireBlock_sound h
  obtain ⟨v, hv, ht⟩ := vs.at_packet i hi
  exact ⟨vs.txns, v, he, hv, ht, v.hash_eq, fun _ hj => v.signer_verified hj⟩

end Svm
