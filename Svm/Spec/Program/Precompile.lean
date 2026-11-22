import Svm.Spec.Runtime.Context
import Svm.Spec.Crypto.Ed25519Sig
import Svm.Spec.Crypto.Ecdsa
import Svm.Spec.Crypto.Keccak256
import Svm.Spec.Codec

/-!
# Signature verification precompiles

Models: Firedancer `fd_precompile_{ed25519,secp256k1,secp256r1}_verify`
(`src/flamenco/runtime/program/fd_precompiles.c`).
Agave: `solana-precompiles` (`ed25519`, `secp256k1`, `secp256r1`).

Under SIMD-0152 a precompile instruction carries a list of offset records; each names where
a signature, a public key and a message are, possibly in the data of other
instructions of the same transaction.  The instruction succeeds iff every
signature verifies.  Programs then inspect the instruction through the
instructions sysvar to learn what was signed.

Errors are custom instruction errors (`PrecompileError`).

SIMD-0152 calls for rejecting zero signatures. Firedancer
`fd_precompiles.c` and Agave `precompiles/src/{ed25519,secp256k1}.rs`
retain the historical empty-list success case for those two programs.
The SIMD-0075 P-256 precompile has no such exception.
-/

namespace Svm.Precompile

def errSignature : U32 := 2
def errDataOffset : U32 := 3
def errInstrDataSize : U32 := 4

/-- Firedancer `fd_precompile_get_instr_data`: `sz` bytes at `offset` of the
data of instruction `index` of the transaction; index 0xFFFF is the current
instruction. -/
def instrData (t : TxnCtx) (current : ByteArray) (index offset sz : Nat) : Except InstrError ByteArray := do
  let data ←
    if index = 0xFFFF then pure current
    else match t.txnInstrData[index]? with
      | some d => pure d
      | none => throw (.custom errDataOffset)
  if offset + sz > data.size then throw (.custom errSignature)
  return data.extract offset (offset + sz)

/-- One offsets record: instruction index and offset of the signature and
of the public key; offset, size and instruction index of the message. -/
structure Offsets where
  sigOff : Nat
  sigIx : Nat
  keyOff : Nat
  keyIx : Nat
  msgOff : Nat
  msgSz : Nat
  msgIx : Nat
  deriving Inhabited

open Bincode Codec in
/-- The 14-byte record with 16-bit instruction indices (ed25519, secp256r1). -/
def offsets16 : Codec Offsets := record do
  let sigOff ← field (·.sigOff) u16
  let sigIx ← field (·.sigIx) u16
  let keyOff ← field (·.keyOff) u16
  let keyIx ← field (·.keyIx) u16
  let msgOff ← field (·.msgOff) u16
  let msgSz ← field (·.msgSz) u16
  let msgIx ← field (·.msgIx) u16
  return { sigOff, sigIx, keyOff, keyIx, msgOff, msgSz, msgIx }

open Bincode Codec in
/-- The 11-byte record with 8-bit instruction indices (secp256k1). -/
def offsets8 : Codec Offsets := record do
  let sigOff ← field (·.sigOff) u16
  let sigIx ← field (·.sigIx) u8
  let keyOff ← field (·.keyOff) u16
  let keyIx ← field (·.keyIx) u8
  let msgOff ← field (·.msgOff) u16
  let msgSz ← field (·.msgSz) u16
  let msgIx ← field (·.msgIx) u8
  return { sigOff, sigIx, keyOff, keyIx, msgOff, msgSz, msgIx }

/-- Where an instruction's offsets records are: their codec and width, and
where the first starts, after the count byte (and, with 16-bit indices, a
padding byte). -/
structure Records where
  codec : Bincode.Codec Offsets
  size : Nat
  start : Nat

/-- Firedancer `SIGNATURE_OFFSETS_SERIALIZED_SIZE` and `SIGNATURE_OFFSETS_START`. -/
def records16 : Records := ⟨offsets16, 14, 2⟩

/-- Firedancer `SECP256K1_SIGNATURE_OFFSETS_SERIALIZED_SIZE` and
`SECP256K1_SIGNATURE_OFFSETS_START`. -/
def records8 : Records := ⟨offsets8, 11, 1⟩

/-- The instruction data that `count` records take up. -/
def Records.bytes (r : Records) (count : Nat) : Nat := r.start + count * r.size

/-- Check every record with `verify sig key msg`. -/
def verifyAll (t : TxnCtx) (data : ByteArray) (count : Nat) (r : Records) (sigSz keySz : Nat)
    (verify : ByteArray → ByteArray → ByteArray → Bool) : Except InstrError Unit := do
  for i in [0:count] do
    let o := r.codec.readAt r.size data (r.start + i * r.size)
    let sig ← instrData t data o.sigIx o.sigOff sigSz
    let key ← instrData t data o.keyIx o.keyOff keySz
    let msg ← instrData t data o.msgIx o.msgOff o.msgSz
    if !verify sig key msg then throw (.custom errSignature)

/-- An empty list passes: only its count byte (and padding), with count 0. -/
def ed25519 (t : TxnCtx) (data : ByteArray) : Except InstrError Unit := do
  if data.size < records16.bytes 1 then
    if data.size = records16.start && data.get! 0 = 0 then return
    throw (.custom errInstrDataSize)
  let count := (data.get! 0).toNat
  if count = 0 || data.size < records16.bytes count then throw (.custom errInstrDataSize)
  verifyAll t data count records16 64 32 fun sig key msg => Crypto.Ed25519.verify msg sig key

/-- The key is an Ethereum address: the last 20 bytes of the Keccak-256 of
the public key recovered from the signature over the message's Keccak-256.
An empty list passes. -/
def secp256k1 (t : TxnCtx) (data : ByteArray) : Except InstrError Unit := do
  if data.size < records8.bytes 1 then
    if data.size = records8.start && data.get! 0 = 0 then return
    throw (.custom errInstrDataSize)
  let count := (data.get! 0).toNat
  if count = 0 || data.size < records8.bytes count then throw (.custom errInstrDataSize)
  verifyAll t data count records8 65 20 fun sig addr msg =>
    match Crypto.secp256k1Recover (Crypto.Keccak256.hash msg) (sig.extract 0 64) (sig.get! 64).toNat with
    | some pk => (Crypto.Keccak256.hash pk).extract 12 32 = addr
    | none => false

/-- SIMD-0075: one to eight P-256 signatures with compressed public keys and low S. -/
def secp256r1 (t : TxnCtx) (data : ByteArray) : Except InstrError Unit := do
  if data.size < records16.bytes 1 then throw (.custom errInstrDataSize)
  let count := (data.get! 0).toNat
  if count = 0 || count > 8 || data.size < records16.bytes count then throw (.custom errInstrDataSize)
  verifyAll t data count records16 64 33 fun sig key msg => Crypto.secp256r1Verify msg sig key

/-- Run the precompile `key` names. -/
def execute (key : Pubkey) (t : TxnCtx) (data : ByteArray) : Except InstrError Unit :=
  if key = Pubkey.ed25519Precompile then ed25519 t data
  else if key = Pubkey.secp256k1Precompile then secp256k1 t data
  else secp256r1 t data

end Svm.Precompile
