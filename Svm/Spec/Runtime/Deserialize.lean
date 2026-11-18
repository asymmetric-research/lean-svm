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

/-- Deserialization updates accounts one by one; a failure keeps the
updates made before it. -/
abbrev M := ExceptT InstrError (StateM TxnCtx)

/-- Apply a fallible update to the accounts. -/
def upd (f : TxnCtx → Except InstrError TxnCtx) : M Unit := do
  match f (← get) with
  | .ok t => set t
  | .error e => throw e

def acctOf (instr : InstrInfo) (i : Nat) : M Account := do
  match (← get).instrAcct? instr i with
  | some (_, a) => pure a
  | none => throw .missingAccount

/-- Process one aligned instruction position. A duplicate advances past its
marker and retains the state established by the first reference to the slot.
The step is reducible so account invariants can follow the loop body. -/
@[inline, reducible] def abiV1Step (cfg : SerializeCfg) (instr : InstrInfo) (preLens : Array Nat)
    (buf : ByteArray) (i : Nat) (cursor : Nat × Array Nat) : M (ForInStep (Nat × Array Nat)) := do
  let idx := instr.accounts[i]!.indexInTxn
  let mut start := cursor.1 + 1
  if cursor.2.contains idx then return .yield (start + 7, cursor.2)
  let seen := cursor.2.push idx
  -- is_signer, is_writable, executable, padding, key
  start := start + 1 + 1 + 1 + 4 + 32
  let owner := buf.extract start (start + 32)
  start := start + 32
  let lamports := u64At buf start
  if lamports ≠ (← acctOf instr i).lamports then upd (·.setLamports instr i lamports)
  start := start + 8
  let postLen := u64At buf start
  start := start + 8
  let preLen := preLens[i]!
  let alignPad := Serialize.alignUp preLen bpfAlignOfU128 - preLen
  if postLen - preLen > maxPermittedDataIncrease ∨ postLen > maxPermittedDataLength then
    throw .invalidRealloc
  let postData := buf.extract start (start + postLen)
  let acc ← acctOf instr i
  if !cfg.vasAdjust then
    if start + postLen > buf.size then throw .invalidArgument
    match (← get).canDataBeResized instr i postLen with
    | .ok () => upd (·.setDataFromSlice instr i postData)
    | .error e =>
      if acc.data.size ≠ postLen ∨ acc.data ≠ postData then throw e
  else if !cfg.directMapping && ((← get).canDataBeChanged instr i).isOk then
    if start + postLen > buf.size then throw .invalidArgument
    upd (·.setDataFromSlice instr i postData)
  else if acc.data.size ≠ postLen then
    upd (·.setDataLength instr i postLen)
  start := start + (if !(cfg.vasAdjust && cfg.directMapping)
    then maxPermittedDataIncrease + preLen + alignPad else bpfAlignOfU128)
  start := start + 8
  let some ownerKey := Pubkey.ofBytes? owner | throw .invalidArgument
  if (← acctOf instr i).owner ≠ ownerKey then upd (·.setOwner instr i ownerKey)
  return .yield (start, seen)

/-- ABI v1 (aligned; loaders v2 and v3). -/
def abiV1 (cfg : SerializeCfg) (instr : InstrInfo) (preLens : Array Nat) (buf : ByteArray) :
    M Unit := do
  let _ ← forIn [0:instr.accounts.size] (8, #[]) (abiV1Step cfg instr preLens buf)
  pure ()

/-- ABI v0 (unaligned; the deprecated loader).  Lengths cannot change and
owner changes are ignored. -/
def abiV0 (cfg : SerializeCfg) (instr : InstrInfo) (preLens : Array Nat) (buf : ByteArray) :
    M Unit := do
  let mut cursor := 8
  let mut seen : Array Nat := #[]
  for i in [0:instr.accounts.size] do
    let idx := instr.accounts[i]!.indexInTxn
    cursor := cursor + 1
    if seen.contains idx then continue
    seen := seen.push idx
    cursor := cursor + 1 + 1 + 32
    let lamports := u64At buf cursor
    if (← acctOf instr i).lamports ≠ lamports then upd (·.setLamports instr i lamports)
    cursor := cursor + 8 + 8
    let preLen := preLens[i]!
    let postData := buf.extract cursor (cursor + preLen)
    let acc ← acctOf instr i
    if !cfg.vasAdjust then
      match (← get).canDataBeResized instr i preLen with
      | .ok () => upd (·.setDataFromSlice instr i postData)
      | .error e =>
        if acc.data.size ≠ preLen ∨ postData ≠ acc.data then throw e
    else if !cfg.directMapping && ((← get).canDataBeChanged instr i).isOk then
      upd (·.setDataFromSlice instr i postData)
    else if acc.data.size ≠ preLen then
      upd (·.setDataLength instr i preLen)
    if !(cfg.vasAdjust && cfg.directMapping) then cursor := cursor + preLen
    cursor := cursor + 32 + 1 + 8
  if cursor > buf.size then throw .invalidArgument

end Deserialize

/-- Write the program's output back to the accounts.  On failure the
accounts keep the updates made up to that point. -/
def deserializeParameters (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo)
    (isDeprecated : Bool) (preLens : Array Nat) (buf : ByteArray) :
    Except InstrError Unit × TxnCtx :=
  ((if isDeprecated then Deserialize.abiV0 cfg instr preLens buf
    else Deserialize.abiV1 cfg instr preLens buf).run).run t

end Svm
