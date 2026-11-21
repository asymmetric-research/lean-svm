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

private abbrev Read := StateT Rd Option
private def take (n : Nat) : Read ByteArray := fun r => r.take n
private def seqN (n : Nat) (f : Read α) : Read (Array α) := Rd.many f n
private def vec (limit : Nat) (f : Read α) : Read (Array α) := do
  let n ← Rd.compactU16
  guard (n ≤ limit)
  seqN n f
private def field : Read ByteArray := do take (← Rd.compactU16)

private def readOld (n : Nat) : Read Txn := do
  let tag ← Rd.u8
  let version := if tag = 128 then TxnVersion.v0 else .legacy
  let required ← if tag = 128 then Rd.u8 else pure tag
  guard (required = n)
  let rs ← Rd.u8
  let ru ← Rd.u8
  let keys ← vec 64 Rd.key
  let h ← take 32
  -- SIMD-0160 limits top-level instructions at admission; the execution
  -- trace limit (which includes CPIs) is a separate check.
  let instrs ← vec 64 do
    let p ← Rd.u8
    let accts ← field
    -- SIMD-0406 counts references, including repeated indices, not distinct keys.
    guard (accts.size ≤ 255)
    return { programIdx := p, accounts := accts.data.map UInt8.toNat, data := ← field : CompiledInstr }
  let lookups ← if version = .v0 then vec 127 do
    let k ← Rd.key
    let w ← field
    let r ← field
    guard (w.size + r.size > 0)
    return { key := k, writable := w.data.map UInt8.toNat, readonly := r.data.map UInt8.toNat }
    else pure #[]
  return ⟨version, n, rs, ru, keys, h, instrs, lookups, {}⟩

private def readV1 (n : Nat) : Read Txn := do
  let rs ← Rd.u8
  let ru ← Rd.u8
  let mask ← Rd.u32
  guard (mask < 32 ∧ (mask % 4 = 0 ∨ mask % 4 = 3))
  let h ← take 32
  let ni ← Rd.u8
  let nk ← Rd.u8
  guard (ni ≤ 64 ∧ nk ≤ 64)
  let keys ← seqN nk Rd.key
  let opt (bit : Nat) (f : Read Nat) : Read (Option Nat) :=
    if mask &&& bit = 0 then pure none else some <$> f
  let cfg : V1Config := ⟨← opt 1 Rd.u64, ← opt 4 Rd.u32, ← opt 8 Rd.u32, ← opt 16 Rd.u32⟩
  if let some heap := cfg.heapSize then
    guard (32768 ≤ heap ∧ heap ≤ 262144 ∧ heap % 1024 = 0)
  let headers ← seqN ni do return (← Rd.u8, ← Rd.u8, ← Rd.u16)
  let instrs ← headers.mapM fun (p, a, d) => do
    let accts ← take a
    return { programIdx := p, accounts := accts.data.map UInt8.toNat, data := ← take d }
  return ⟨.v1, n, rs, ru, keys, h, instrs, #[], cfg⟩

structure Signed where
  txn : Txn
  message : ByteArray
  signatures : Array ByteArray

def parse (raw : ByteArray) : Option Signed := do
  let (first, r) ← (⟨raw, 0⟩ : Rd).u8
  let v1 := first == 129
  guard (raw.size ≤ (if v1 then 4096 else 1232))
  let (n, r) ← if v1 then r.u8 else pure (first, r)
  guard (1 ≤ n ∧ n ≤ 12)
  let sigs := seqN n (take 64)
  let (signed, endPos) ← if v1 then do
      let (tx, r) ← readV1 n r
      let msg := raw.extract 0 r.pos
      let (ss, r) ← sigs r
      pure (Signed.mk tx msg ss, r.pos)
    else do
      let (ss, r) ← sigs r
      let (tx, stop) ← readOld n r
      pure (Signed.mk tx (raw.extract r.pos stop.pos) ss, stop.pos)
  let tx := signed.txn
  let total := tx.lookups.foldl (fun k l => k + l.writable.size + l.readonly.size) tx.staticKeys.size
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
