import Svm.Spec.Bincode
import Svm.Spec.Txn.Encoding
import Svm.Spec.Crypto.Ed25519Sig

/-! Checked admission from the original packet. The two transaction layouts
follow `fd_txn_parse_core` and `fd_txn_msg_sz` (legacy/v0 prefix signatures;
SIMD-0385 v1 suffix signatures). The v1 signature covers the version byte,
configuration, addresses and instructions; there are no lookup tables.
Bank-dependent checks still run in `admitTxn`. -/

namespace Svm.Wire
open Bincode

structure Signed where
  txn : Txn
  message : ByteArray
  signatures : Array ByteArray

/-- A prefix-signed message starts with the v0 tag or the legacy signature count. -/
def readLegacyOrV0 (r : Rd) : Option (Txn × Rd) := do
  let (first, _) ← r.u8
  if first = 128 then
    let ((body, lookups), stop) ← v0Message.dec r
    return (⟨body, .v0 lookups⟩, stop)
  else
    let (body, stop) ← legacyMessage.dec r
    return (⟨body, .legacy⟩, stop)

def parse (raw : ByteArray) : Option Signed := do
  let (first, r) ← Codec.u8.dec ⟨raw, 0⟩
  let v1 := first == 129
  guard (raw.size ≤ (if v1 then txnMtu else txnMtuV0))
  let (n, r) ← if v1 then Codec.u8.dec r else pure (first, r)
  guard (1 ≤ n ∧ n ≤ 12)
  let sigs := (Codec.many n (Codec.bytes 64)).dec
  let (signed, endPos) ← if v1 then do
      -- A v1 message starts at the version byte; its signatures follow it.
      let ((body, config), r) ← v1Message.dec ⟨raw, 0⟩
      let (ss, r') ← sigs r
      pure (Signed.mk ⟨body, .v1 config⟩ (raw.extract 0 r.pos) ss, r'.pos)
    else do
      let (ss, r) ← sigs r
      let (tx, stop) ← readLegacyOrV0 r
      guard (tx.numSignatures = n)
      pure (Signed.mk tx (raw.extract r.pos stop.pos) ss, stop.pos)
  let tx := signed.txn
  let total := tx.numAccountKeys
  guard (endPos = raw.size ∧ tx.numReadonlySigned < n ∧ n + tx.numReadonlyUnsigned ≤ tx.staticKeys.size
    ∧ total ≤ 64)
  guard (tx.instrs.all fun ix => ix.programIdx > 0 && ix.programIdx < tx.staticKeys.size &&
    ix.accounts.all (· < total))
  return signed

/-- The strict transaction verifier: Agave compares compressed R; Firedancer
compares points. Canonical y for R plus the existing small-order exclusion
gives the compressed comparison (x=0 is small order). A is hashed as received. -/
def verifySignature (msg sig key : ByteArray) : Bool :=
  sig.size == 64 && loadLE sig 0 32 % 2^255 < Crypto.Ed25519.p &&
    Crypto.Ed25519.verify msg sig key

def Signed.authenticated (s : Signed) : Bool :=
  s.txn.numSignatures == s.signatures.size && s.txn.numSignatures > 0 &&
    (List.range s.txn.numSignatures).all fun i =>
      match s.signatures[i]?, s.txn.staticKeys[i]? with
      | some sig, some k => verifySignature s.message sig k.bytes
      | _, _ => false

structure VerifiedTxn (raw : ByteArray) extends Signed where
  parsed : parse raw = some toSigned
  signedBytes : txn.messageBytes = message
  authenticated : toSigned.authenticated = true

inductive Error where
  | malformedPacket | noncanonicalMessage | invalidSignature
  deriving DecidableEq, Repr

instance : ToString Error where
  toString
    | .malformedPacket => "malformed wire transaction"
    | .noncanonicalMessage => "noncanonical wire message"
    | .invalidSignature => "invalid transaction signature"

def verify (raw : ByteArray) : Except Error (VerifiedTxn raw) :=
  match h : parse raw with
  | none => .error .malformedPacket
  | some s =>
    if hb : s.txn.messageBytes = s.message then
      if hv : s.authenticated = true then .ok ⟨s, h, hb, hv⟩
      else .error .invalidSignature
    else .error .noncanonicalMessage

theorem VerifiedTxn.verify_eq {raw} (v : VerifiedTxn raw) : verify raw = .ok v := by
  obtain ⟨s, hp, hb, hv⟩ := v
  unfold verify
  split
  · simp_all
  · rename_i s' h
    have he := Option.some.inj (h.symm.trans hp)
    subst s'
    simp [hb, hv]

theorem VerifiedTxn.hash_eq {raw} (v : VerifiedTxn raw) :
    v.txn.messageHash = Svm.messageHash v.message := by
  unfold Txn.messageHash
  rw [v.signedBytes]

/-- Each signer privilege used by the executor has a corresponding
signature under that key, checked against the signed packet slice. -/
theorem VerifiedTxn.signer_verified {raw} (v : VerifiedTxn raw) {i}
    (hi : v.txn.isSigner i = true) :
    ∃ sig k, v.signatures[i]? = some sig ∧ v.txn.staticKeys[i]? = some k ∧
      verifySignature v.message sig k.bytes = true := by
  have h := v.authenticated
  simp only [Signed.authenticated, Bool.and_eq_true, List.all_eq_true] at h
  have hx := h.2 i (List.mem_range.mpr (of_decide_eq_true hi))
  split at hx <;> simp_all

end Svm.Wire
