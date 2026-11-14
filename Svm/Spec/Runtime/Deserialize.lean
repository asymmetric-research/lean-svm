import Svm.Spec.Runtime.Borrowed
import Svm.Spec.Runtime.Serialize

/-!
# Program output deserialization

After a program returns successfully, the account metadata and data it
left in the input region are written back to the accounts, each change
going through the account modification rules.

Models: Firedancer `fd_bpf_loader_input_deserialize_parameters`
(`src/flamenco/runtime/program/fd_bpf_loader_serialization.c`).
Agave: `program-runtime/src/serialization.rs` (`deserialize_parameters`).

`buf` is the serialization buffer as the program left it.  Account data
that was mapped directly (direct mapping) already lives in the accounts.
-/

namespace Svm

/-- The serialization buffer after execution: every region backed by the
buffer is written back at its offset. -/
def Serialized.bufferAfter (sr : Serialized) (regions : Array InputRegion) : ByteArray :=
  (sr.regions.zip regions).foldl (init := sr.buffer) fun buf (desc, r) =>
    if desc.direct then buf else r.data.copySlice 0 buf desc.bufOff r.data.size

namespace Deserialize

def u64At (b : ByteArray) (off : Nat) : Nat := loadLE b off 8

/-- ABI v1 (aligned; loaders v2 and v3). -/
def abiV1 (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo) (preLens : Array Nat)
    (buf : ByteArray) : Except InstrError TxnCtx := do
  let mut t := t
  let mut start := 8
  let mut seen : Array Nat := #[]
  for i in [0:instr.accounts.size] do
    let idx := instr.accounts[i]!.indexInTxn
    start := start + 1
    if seen.contains idx then
      start := start + 7
      continue
    seen := seen.push idx
    -- is_signer, is_writable, executable, padding, key
    start := start + 1 + 1 + 1 + 4 + 32
    let owner := buf.extract start (start + 32)
    start := start + 32
    let lamports := u64At buf start
    let some (_, acc) := t.instrAcct? instr i | throw .missingAccount
    if lamports ≠ acc.lamports then t ← t.setLamports instr i lamports
    start := start + 8
    let postLen := u64At buf start
    start := start + 8
    let preLen := preLens[i]!
    let alignPad := Serialize.alignUp preLen bpfAlignOfU128 - preLen
    if postLen - preLen > maxPermittedDataIncrease ∨ postLen > maxPermittedDataLength then
      throw .invalidRealloc
    let postData := buf.extract start (start + postLen)
    let some (_, acc) := t.instrAcct? instr i | throw .missingAccount
    if !cfg.vasAdjust then
      if start + postLen > buf.size then throw .invalidArgument
      match t.canDataBeResized instr i postLen with
      | .ok () => t ← t.setDataFromSlice instr i postData
      | .error e =>
        if acc.data.size ≠ postLen ∨ acc.data ≠ postData then throw e
    else if !cfg.directMapping && (t.canDataBeChanged instr i).isOk then
      if start + postLen > buf.size then throw .invalidArgument
      t ← t.setDataFromSlice instr i postData
    else if acc.data.size ≠ postLen then
      t ← t.setDataLength instr i postLen
    start := start + (if !(cfg.vasAdjust && cfg.directMapping)
      then maxPermittedDataIncrease + preLen + alignPad else bpfAlignOfU128)
    start := start + 8
    let some (_, acc) := t.instrAcct? instr i | throw .missingAccount
    let some ownerKey := Pubkey.ofBytes? owner | throw .invalidArgument
    if acc.owner ≠ ownerKey then t ← t.setOwner instr i ownerKey
  return t

/-- ABI v0 (unaligned; the deprecated loader).  Lengths cannot change and
owner changes are ignored. -/
def abiV0 (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo) (preLens : Array Nat)
    (buf : ByteArray) : Except InstrError TxnCtx := do
  let mut t := t
  let mut cursor := 8
  let mut seen : Array Nat := #[]
  for i in [0:instr.accounts.size] do
    let idx := instr.accounts[i]!.indexInTxn
    cursor := cursor + 1
    if seen.contains idx then continue
    seen := seen.push idx
    cursor := cursor + 1 + 1 + 32
    let lamports := u64At buf cursor
    let some (_, acc) := t.instrAcct? instr i | throw .missingAccount
    if acc.lamports ≠ lamports then t ← t.setLamports instr i lamports
    cursor := cursor + 8 + 8
    let preLen := preLens[i]!
    let postData := buf.extract cursor (cursor + preLen)
    let some (_, acc) := t.instrAcct? instr i | throw .missingAccount
    if !cfg.vasAdjust then
      match t.canDataBeResized instr i preLen with
      | .ok () => t ← t.setDataFromSlice instr i postData
      | .error e =>
        if acc.data.size ≠ preLen ∨ postData ≠ acc.data then throw e
    else if !cfg.directMapping && (t.canDataBeChanged instr i).isOk then
      t ← t.setDataFromSlice instr i postData
    else if acc.data.size ≠ preLen then
      t ← t.setDataLength instr i preLen
    if !(cfg.vasAdjust && cfg.directMapping) then cursor := cursor + preLen
    cursor := cursor + 32 + 1 + 8
  if cursor > buf.size then throw .invalidArgument
  return t

end Deserialize

/-- Write the program's output back to the accounts. -/
def deserializeParameters (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo)
    (isDeprecated : Bool) (preLens : Array Nat) (buf : ByteArray) : Except InstrError TxnCtx :=
  if isDeprecated then Deserialize.abiV0 cfg t instr preLens buf
  else Deserialize.abiV1 cfg t instr preLens buf

end Svm
