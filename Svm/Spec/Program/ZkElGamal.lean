import Svm.Spec.Crypto.ZkSigma
import Svm.Spec.Crypto.ZkRange
import Svm.Spec.Runtime.Invoke
import Svm.Spec.Features

/-! SIMD-0153: native ZK ElGamal proof program. Mirrors `fd_zk_elgamal_proof_program.c`
at the Firedancer pin, including its five-byte proof-account ABI, optional
context-state output and error/compute-charge order. -/
namespace Svm.ZkElGamal

inductive Op where
  | close | zero | cipherEquality | commitmentEquality | pubkeyValidity | percentage
  | range64 | range128 | range256 | grouped2 | batch2 | grouped3 | batch3
  deriving DecidableEq

def decode (tag : UInt8) : Option Op :=
  #[.close, .zero, .cipherEquality, .commitmentEquality, .pubkeyValidity, .percentage,
    .range64, .range128, .range256, .grouped2, .batch2, .grouped3, .batch3][tag.toNat]?

structure Layout where
  cost : Nat
  contextBytes : Nat
  proofBytes : Nat

def Op.layout : Op → Layout
  | .close              => ⟨3300, 0, 0⟩
  | .zero               => ⟨6000, 96, 96⟩
  | .cipherEquality     => ⟨8000, 192, 224⟩
  | .commitmentEquality => ⟨6400, 128, 192⟩
  | .pubkeyValidity     => ⟨2600, 32, 64⟩
  | .percentage         => ⟨6500, 104, 256⟩
  | .range64            => ⟨111000, 264, 672⟩
  | .range128           => ⟨200000, 264, 736⟩
  | .range256           => ⟨368000, 264, 800⟩
  | .grouped2           => ⟨6400, 160, 160⟩
  | .batch2             => ⟨13000, 256, 160⟩
  | .grouped3           => ⟨8100, 224, 192⟩
  | .batch3             => ⟨16400, 352, 192⟩

def Op.verify (op : Op) (ctx pf : ByteArray) : Bool :=
  open Crypto.Zk in
  (ctx.size == op.layout.contextBytes && pf.size == op.layout.proofBytes) &&
    (match op with
      | .close => none
      | .zero => zeroCiphertext ctx pf
      | .cipherEquality => equality true ctx pf
      | .commitmentEquality => equality false ctx pf
      | .pubkeyValidity => Crypto.Zk.pubkeyValidity ctx pf
      | .percentage => percentageWithCap ctx pf
      | .range64 => rangeProof 6 ctx pf
      | .range128 => rangeProof 7 ctx pf
      | .range256 => rangeProof 8 ctx pf
      | .grouped2 => grouped 2 false ctx pf
      | .batch2 => grouped 2 true ctx pf
      | .grouped3 => grouped 3 false ctx pf
      | .batch3 => grouped 3 true ctx pf).getD false

inductive Write where
  | lamports (i amount : Nat)
  | data (i : Nat) (bytes : ByteArray)
  | truncate (i : Nat)
  | owner (i : Nat) (key : Pubkey)

def Write.apply (t : TxnCtx) (ix : InstrInfo) : Write → Except InstrError TxnCtx
  | .lamports i amount => t.setLamports ix i amount
  | .data i bytes => t.setDataFromSlice ix i bytes
  | .truncate i => t.setDataLength ix i 0
  | .owner i key => t.setOwner ix i key

/-- A later failed write preserves the scratch state of earlier writes.
The transaction layer handles rollback. -/
def writeAll (ix : InstrInfo) (cu : Nat) (t : TxnCtx) : List Write → InstrOutcome
  | [] => ⟨t,cu,.ok ()⟩
  | w :: rest =>
    match w.apply t ix with
    | .error e => ⟨t,cu,.error e⟩
    | .ok next => writeAll ix cu next rest

private def account (t : TxnCtx) (ix : InstrInfo) (i : Nat) : Except InstrError (Pubkey × Account) := do
  let some (idx,a) := t.instrAcct? ix i | throw .missingAccount
  let some k := t.keys[idx]? | throw .missingAccount
  return (k,a)

private def closeContext (t : TxnCtx) (ix : InstrInfo) : Except InstrError (List Write) := do
  let some signer := ix.accounts[2]? | throw .missingAccount
  if !signer.isSigner then throw .missingRequiredSignature
  let (authority,_) ← account t ix 2
  let (src,a) ← account t ix 0
  let (dst,b) ← account t ix 1
  if src == dst then throw .invalidInstructionData
  if a.owner != Pubkey.zkElGamalProofProgram then throw .invalidAccountOwner
  if a.data.size < 33 then throw .invalidAccountData
  if a.data.get! 32 == 0 then throw .uninitializedAccount
  if a.data.extract 0 32 != authority.bytes then throw .invalidAccountOwner
  if b.lamports+a.lamports ≥ 2^64 then throw .arithmeticOverflow
  return [.lamports 1 (b.lamports+a.lamports), .lamports 0 0, .truncate 0, .owner 0 Pubkey.systemProgram]

private def verifyContext (op : Op) (tag : UInt8) (t : TxnCtx) (ix : InstrInfo) : Except InstrError (List Write) := do
  let len := op.layout.contextBytes + op.layout.proofBytes
  let fromAccount := ix.data.size == 5
  let bytes ← if fromAccount then do
      let (_,a) ← account t ix 0
      let off := loadLE ix.data 1 4
      if off+len > a.data.size then throw .invalidAccountData
      pure (a.data.extract off (off+len))
    else do
      if ix.data.size != 1+len then throw .invalidInstructionData
      pure (ix.data.extract 1 (1+len))
  let ctx := bytes.extract 0 op.layout.contextBytes
  if !op.verify ctx (bytes.extract op.layout.contextBytes len) then throw .invalidInstructionData
  let i := if fromAccount then 1 else 0
  if ix.accounts.size < i+2 then return []
  let (authority,_) ← account t ix (i+1)
  let (_,a) ← account t ix i
  if a.owner != Pubkey.zkElGamalProofProgram then throw .invalidAccountOwner
  if a.data.size < 33 then throw .invalidAccountData
  if a.data.get! 32 != 0 then throw .accountAlreadyInitialized
  if a.data.size != 33+ctx.size then throw .invalidAccountData
  return [.data i ((authority.bytes.push tag) ++ ctx)]

def execute (f : FeatureSet) (t : TxnCtx) (ix : InstrInfo) (cu : Nat) : InstrOutcome := Id.run do
  if !f.active .reenable_zk_elgamal_proof_program || ix.data.isEmpty then return ⟨t,cu,.error .invalidInstructionData⟩
  let tag := ix.data.get! 0
  let some op := decode tag | return ⟨t,cu,.error .invalidInstructionData⟩
  if cu < op.layout.cost then return ⟨t,0,.error .computationalBudgetExceeded⟩
  let cu := cu-op.layout.cost
  match (if op == .close then closeContext t ix else verifyContext op tag t ix) with
  | .error e => return ⟨t,cu,.error e⟩
  | .ok writes => return writeAll ix cu t writes

end Svm.ZkElGamal
