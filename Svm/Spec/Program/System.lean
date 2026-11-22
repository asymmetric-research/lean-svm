import Svm.Spec.Bincode
import Svm.Spec.Runtime.Borrowed
import Svm.Spec.Runtime.Sysvar
import Svm.Spec.Crypto.Sha256

/-!
# System program

Models: Firedancer `src/flamenco/runtime/program/fd_system_program.c`,
`fd_system_program_nonce.c`, `fd_pubkey_create_with_seed`
(`fd_pubkey_utils.c`), `fd_rent_exempt_minimum_balance` (`fd_sysvar_rent1.c`).
Agave: `programs/system/src/system_processor.rs`, `system_instruction.rs`.

Account changes made before a failure persist in the instruction context (as
in Firedancer); the transaction discards them.
-/

namespace Svm

/-! ## Rent -/

/-- `ACCOUNT_STORAGE_OVERHEAD`. -/
def accountStorageOverhead : Nat := 128

/-- Firedancer `fd_rent_exempt_minimum_balance` from the rent sysvar's bincode
(lamports per byte-year, exemption threshold as an IEEE double,
burn percent).  Thresholds 1.0 and 2.0 are exact integer products; any
other threshold goes through `f64` arithmetic and Rust's saturating cast,
modelled with Lean's `Float` (opaque to proofs).  We could consider modelling
the Float of pure UInt64/Nat, for now this is fine though. -/
def rentExemptMinimum (rent : RentSysvar) (dataLen : Nat) : Nat :=
  let lpb := rent.lamportsPerByteYear
  let bits := rent.exemptionThresholdBits
  let bytes := dataLen + accountStorageOverhead
  -- SIMD-0194 sets the threshold to 1.0: the first branch needs no float conversion.
  if bits == 0x3ff0000000000000 then (bytes * lpb) % 2 ^ 64
  else if bits == 0x4000000000000000 then (2 * bytes * lpb) % 2 ^ 64
  else
    let prod := (UInt64.ofNat ((bytes * lpb) % 2 ^ 64)).toFloat * Float.ofBits (UInt64.ofNat bits)
    prod.toUInt64.toNat

/-! ## Instructions -/

namespace System

inductive Instruction where
  | createAccount (lamports space : Nat) (owner : Pubkey)
  | assign (owner : Pubkey)
  | transfer (lamports : Nat)
  | createAccountWithSeed (base : Pubkey) (seed : ByteArray) (lamports space : Nat) (owner : Pubkey)
  | advanceNonceAccount
  | withdrawNonceAccount (lamports : Nat)
  | initializeNonceAccount (authority : Pubkey)
  | authorizeNonceAccount (authority : Pubkey)
  | allocate (space : Nat)
  | allocateWithSeed (base : Pubkey) (seed : ByteArray) (space : Nat) (owner : Pubkey)
  | assignWithSeed (base : Pubkey) (seed : ByteArray) (owner : Pubkey)
  | transferWithSeed (lamports : Nat) (fromSeed : ByteArray) (fromOwner : Pubkey)
  | upgradeNonceAccount
  | createAccountAllowPrefund (lamports space : Nat) (owner : Pubkey)

/-- Bincode `SystemInstruction`, also used by the loader's native CPI. -/
def Instruction.encode (ix : Instruction) : ByteArray :=
  let tag := Bytes.le 4
  let word := Bytes.le 8
  let str := fun (s : ByteArray) => word s.size ++ s
  match ix with
  | .createAccount l n k => tag 0 ++ word l ++ word n ++ k.bytes
  | .assign k => tag 1 ++ k.bytes
  | .transfer l => tag 2 ++ word l
  | .createAccountWithSeed b s l n k => tag 3 ++ b.bytes ++ str s ++ word l ++ word n ++ k.bytes
  | .advanceNonceAccount => tag 4
  | .withdrawNonceAccount l => tag 5 ++ word l
  | .initializeNonceAccount k => tag 6 ++ k.bytes
  | .authorizeNonceAccount k => tag 7 ++ k.bytes
  | .allocate n => tag 8 ++ word n
  | .allocateWithSeed b s n k => tag 9 ++ b.bytes ++ str s ++ word n ++ k.bytes
  | .assignWithSeed b s k => tag 10 ++ b.bytes ++ str s ++ k.bytes
  | .transferWithSeed l s k => tag 11 ++ word l ++ str s ++ k.bytes
  | .upgradeNonceAccount => tag 12
  | .createAccountAllowPrefund l n k => tag 13 ++ word l ++ word n ++ k.bytes

/-- `PACKET_DATA_SIZE`: only this prefix of the data is decoded. -/
def packetDataSize : Nat := 1232

/-- A System instruction is a little-endian `u32` tag followed by the fields
of its variant. Only the first `packetDataSize` bytes are available to the
decoder; bytes after the last field are ignored. -/
def decode (data : ByteArray) : Option Instruction := do
  let r : Bincode.Rd := { b := data.extract 0 packetDataSize }
  let (tag, r) ← r.u32
  match tag with
  | 0 =>
    let (lamports, r) ← r.u64
    let (space, r) ← r.u64
    let (owner, _) ← r.key
    return .createAccount lamports space owner
  | 1 => let (owner, _) ← r.key; return .assign owner
  | 2 => let (l, _) ← r.u64; return .transfer l
  | 3 =>
    let (base, r) ← r.key
    let (seed, r) ← r.str
    let (lamports, r) ← r.u64
    let (space, r) ← r.u64
    let (owner, _) ← r.key
    return .createAccountWithSeed base seed lamports space owner
  | 4 => return .advanceNonceAccount
  | 5 => let (l, _) ← r.u64; return .withdrawNonceAccount l
  | 6 => let (k, _) ← r.key; return .initializeNonceAccount k
  | 7 => let (k, _) ← r.key; return .authorizeNonceAccount k
  | 8 => let (s, _) ← r.u64; return .allocate s
  | 9 =>
    let (base, r) ← r.key
    let (seed, r) ← r.str
    let (space, r) ← r.u64
    let (owner, _) ← r.key
    return .allocateWithSeed base seed space owner
  | 10 =>
    let (base, r) ← r.key
    let (seed, r) ← r.str
    let (owner, _) ← r.key
    return .assignWithSeed base seed owner
  | 11 =>
    let (lamports, r) ← r.u64
    let (seed, r) ← r.str
    let (owner, _) ← r.key
    return .transferWithSeed lamports seed owner
  | 12 => return .upgradeNonceAccount
  | 13 =>
    let (lamports, r) ← r.u64
    let (space, r) ← r.u64
    let (owner, _) ← r.key
    return .createAccountAllowPrefund lamports space owner
  | _ => none

/-- `SystemError` codes, returned as custom errors. -/
def errAccountAlreadyInUse : U32 := 0
def errResultWithNegativeLamports : U32 := 1
def errInvalidAccountDataLength : U32 := 3
def errAddressWithSeedMismatch : U32 := 5
def errNonceNoRecentBlockhashes : U32 := 6
def errNonceBlockhashNotExpired : U32 := 7

/-! ## Nonce state -/

/-- bincode `nonce::versions::Versions`. -/
structure NonceState where
  /-- 0 = legacy, 1 = current. -/
  version : Nat
  /-- authority, durable nonce, lamports per signature; `none` when
  uninitialized. -/
  data : Option (Pubkey × ByteArray × Nat)

def NonceState.decode (d : ByteArray) : Option NonceState := do
  let r : Bincode.Rd := { b := d }
  let (version, r) ← r.u32
  if version > 1 then none
  let (kind, r) ← r.u32
  match kind with
  | 0 => return { version, data := none }
  | 1 =>
    let (auth, r) ← r.key
    let (nonce, r) ← r.take 32
    let (lps, _) ← r.u64
    return { version, data := some (auth, nonce, lps) }
  | _ => none

def NonceState.encode (s : NonceState) : ByteArray :=
  match s.data with
  | none => Bytes.le 4 s.version ++ Bytes.le 4 0
  | some (auth, nonce, lps) => Bytes.le 4 s.version ++ Bytes.le 4 1 ++ auth.bytes ++ nonce ++ Bytes.le 8 lps

/-- `DURABLE_NONCE` derived from a blockhash. -/
def durableNonce (blockhash : ByteArray) : ByteArray :=
  Crypto.Sha256.hash ("DURABLE_NONCE".toUTF8 ++ blockhash)

/-! ## Execution -/

/-- What the system program reads besides its accounts. -/
structure Env where
  sysvars : SysvarCache
  /-- Newest entry of the bank's blockhash queue: hash and lamports per
  signature. -/
  lastBlockhash : ByteArray × Nat
  allowPrefund : Bool

/-- State persists across a failure, as account changes do in Firedancer. -/
abbrev M := ExceptT InstrError (StateM (TxnCtx × InstrInfo))

def txn : M TxnCtx := return (← get).1
def instr : M InstrInfo := return (← get).2
def setTxn (t : TxnCtx) : M Unit := modify fun (_, i) => (t, i)
def lift (f : TxnCtx → InstrInfo → Except InstrError TxnCtx) : M Unit := do
  match f (← txn) (← instr) with
  | .ok t => setTxn t
  | .error e => throw e
def custom (c : U32) : M α := throw (.custom c)

/-- Firedancer `fd_exec_instr_ctx_get_key_of_account_at_index`: an index past
the instruction's accounts is `MissingAccount`. -/
def keyAt (i : Nat) : M Pubkey := do
  let some ia := (← instr).accounts[i]? | throw .missingAccount
  let some k := (← txn).keys[ia.indexInTxn]? | throw .missingAccount
  return k

def acctAt (i : Nat) : M Account := do
  let some (_, a) := (← txn).instrAcct? (← instr) i | throw .missingAccount
  return a

def requireAccts (n : Nat) : M Unit := do
  if (← instr).accounts.size < n then throw .missingAccount

/-- Firedancer `fd_instr_acc_is_signer_idx` with its error. -/
def isSigner (i : Nat) : M Bool := do
  let some ia := (← instr).accounts[i]? | throw .missingAccount
  return ia.isSigner

/-- Firedancer `fd_exec_instr_ctx_any_signed`. -/
def anySigned (k : Pubkey) : M Bool := do
  let t ← txn
  return (← instr).accounts.any fun ia => ia.isSigner && t.keys[ia.indexInTxn]? == some k

def setLamports (i lamports : Nat) : M Unit := lift fun t ins => t.setLamports ins i lamports

def checkedAdd (i amt : Nat) : M Unit := do
  let a ← acctAt i
  if a.lamports + amt ≥ 2 ^ 64 then throw .arithmeticOverflow
  setLamports i (a.lamports + amt)

def checkedSub (i amt : Nat) : M Unit := do
  let a ← acctAt i
  if amt > a.lamports then throw .arithmeticOverflow
  setLamports i (a.lamports - amt)

/-- Firedancer `fd_pubkey_create_with_seed`: the address derived from a base
key, a seed of at most 32 bytes and an owner. -/
def addressWithSeed (base : Pubkey) (seed : ByteArray) (owner : Pubkey) :
    Except InstrError Pubkey := do
  if seed.size > 32 then throw (.custom 0)
  if owner.bytes.extract 11 32 == pdaMarkerBytes then throw (.custom 2)
  let h := Crypto.Sha256.hash (base.bytes ++ seed ++ owner.bytes)
  let some k := Pubkey.ofBytes? h | throw .genericError
  return k
where pdaMarkerBytes : ByteArray := "ProgramDerivedAddress".toUTF8

def createWithSeed (base : Pubkey) (seed : ByteArray) (owner : Pubkey) : M Pubkey :=
  match addressWithSeed base seed owner with
  | .ok k => pure k
  | .error e => throw e

def verifySeedAddress (expected base : Pubkey) (seed : ByteArray) (owner : Pubkey) : M Unit := do
  if (← createWithSeed base seed owner) ≠ expected then custom errAddressWithSeedMismatch

/-- Firedancer `fd_system_program_transfer_verified`. -/
def transferVerified (amount fromIdx toIdx : Nat) : M Unit := do
  let src ← acctAt fromIdx
  if src.data.size ≠ 0 then throw .invalidArgument
  if amount > src.lamports then custom errResultWithNegativeLamports
  checkedSub fromIdx amount
  checkedAdd toIdx amount

/-- Firedancer `fd_system_program_transfer`. -/
def transfer (amount fromIdx toIdx : Nat) : M Unit := do
  if !(← isSigner fromIdx) then throw .missingRequiredSignature
  transferVerified amount fromIdx toIdx

/-- Firedancer `fd_system_program_allocate`. -/
def allocate (i space : Nat) (authority : Pubkey) : M Unit := do
  if !(← anySigned authority) then throw .missingRequiredSignature
  let a ← acctAt i
  if a.data.size ≠ 0 || a.owner ≠ Pubkey.systemProgram then custom errAccountAlreadyInUse
  if space > maxPermittedDataLength then custom errInvalidAccountDataLength
  lift fun t ins => t.setDataLength ins i space

/-- Firedancer `fd_system_program_assign`. -/
def assign (i : Nat) (owner authority : Pubkey) : M Unit := do
  if (← acctAt i).owner = owner then return
  if !(← anySigned authority) then throw .missingRequiredSignature
  lift fun t ins => t.setOwner ins i owner

def allocateAndAssign (i space : Nat) (owner authority : Pubkey) : M Unit := do
  allocate i space authority
  assign i owner authority

/-- Firedancer `fd_system_program_create_account`. -/
def createAccount (fromIdx toIdx lamports space : Nat) (owner authority : Pubkey) : M Unit := do
  if (← acctAt toIdx).lamports ≠ 0 then custom errAccountAlreadyInUse
  allocateAndAssign toIdx space owner authority
  transfer lamports fromIdx toIdx

def requireKey (i : Nat) (k : Pubkey) : M Unit := do
  if (← keyAt i) ≠ k then throw .invalidArgument

def requireRecentBlockhashes (i : Nat) (env : Env) : M Unit := do
  requireKey i Pubkey.sysvarRecentBlockhashes
  if env.sysvars.recentBlockhashes.isNone then throw .unsupportedSysvar

def requireRent (i : Nat) (env : Env) : M RentSysvar := do
  requireKey i Pubkey.sysvarRent
  let some r := env.sysvars.rent | throw .unsupportedSysvar
  return r

def recentBlockhashesEmpty (env : Env) : Bool :=
  match env.sysvars.recentBlockhashes with
  | some d => d.entries.isEmpty
  | none => true

/-- Firedancer `fd_system_program_set_nonce_state`: overwrite the start of
the account's data. -/
def setNonceState (i : Nat) (s : NonceState) : M Unit :=
  lift fun t ins => t.writeDataAt ins i 0 s.encode

def decodeNonce (i : Nat) : M NonceState := do
  let some s := NonceState.decode (← acctAt i).data | throw .invalidAccountData
  return s

def advanceNonce (env : Env) : M Unit := do
  requireAccts 1
  let _ ← acctAt 0
  requireRecentBlockhashes 1 env
  if recentBlockhashesEmpty env then custom errNonceNoRecentBlockhashes
  if !TxnCtx.isWritableIdx (← instr) 0 then throw .invalidArgument
  let s ← decodeNonce 0
  let some (auth, nonce, _) := s.data | throw .invalidAccountData
  if !(← anySigned auth) then throw .missingRequiredSignature
  let (bh, lps) := env.lastBlockhash
  let next := durableNonce bh
  if nonce == next then custom errNonceBlockhashNotExpired
  setNonceState 0 { version := 1, data := some (auth, next, lps) }

def withdrawNonce (env : Env) (amount : Nat) : M Unit := do
  requireAccts 2
  requireRecentBlockhashes 2 env
  let rent ← requireRent 3 env
  let src ← acctAt 0
  if !TxnCtx.isWritableIdx (← instr) 0 then throw .invalidArgument
  let s ← decodeNonce 0
  match s.data with
  | none =>
    if amount > src.lamports then throw .insufficientFunds
    if !(← anySigned (← keyAt 0)) then throw .missingRequiredSignature
  | some (auth, nonce, _) =>
    if amount = src.lamports then
      if nonce == durableNonce env.lastBlockhash.1 then custom errNonceBlockhashNotExpired
      if !(← anySigned auth) then throw .missingRequiredSignature
      setNonceState 0 { version := 1, data := none }
    else
      let minBalance := rentExemptMinimum rent src.data.size
      if amount + minBalance ≥ 2 ^ 64 then throw .insufficientFunds
      if amount + minBalance > src.lamports then throw .insufficientFunds
      if !(← anySigned auth) then throw .missingRequiredSignature
  checkedSub 0 amount
  checkedAdd 1 amount

def initializeNonce (env : Env) (authority : Pubkey) : M Unit := do
  requireAccts 1
  let _ ← acctAt 0
  requireRecentBlockhashes 1 env
  if recentBlockhashesEmpty env then custom errNonceNoRecentBlockhashes
  let rent ← requireRent 2 env
  if !TxnCtx.isWritableIdx (← instr) 0 then throw .invalidArgument
  let s ← decodeNonce 0
  if s.data.isSome then throw .invalidAccountData
  let a ← acctAt 0
  if a.lamports < rentExemptMinimum rent a.data.size then throw .insufficientFunds
  let (bh, lps) := env.lastBlockhash
  setNonceState 0 { version := 1, data := some (authority, durableNonce bh, lps) }

def authorizeNonce (authority : Pubkey) : M Unit := do
  requireAccts 1
  let _ ← acctAt 0
  if !TxnCtx.isWritableIdx (← instr) 0 then throw .invalidArgument
  let s ← decodeNonce 0
  let some (auth, nonce, lps) := s.data | throw .invalidAccountData
  if !(← anySigned auth) then throw .missingRequiredSignature
  setNonceState 0 { version := s.version, data := some (authority, nonce, lps) }

def upgradeNonce : M Unit := do
  requireAccts 1
  let a ← acctAt 0
  if a.owner ≠ Pubkey.systemProgram then throw .invalidAccountOwner
  if !TxnCtx.isWritableIdx (← instr) 0 then throw .invalidArgument
  let s ← decodeNonce 0
  if s.version ≠ 0 then throw .invalidArgument
  let some (auth, nonce, lps) := s.data | throw .invalidArgument
  setNonceState 0 { version := 1, data := some (auth, durableNonce nonce, lps) }

/-- Firedancer `fd_system_program_execute` after its 150-unit charge. -/
def execute (env : Env) (data : ByteArray) : M Unit := do
  let some ix := decode data | throw .invalidInstructionData
  match ix with
  | .createAccount lamports space owner =>
    requireAccts 2
    let authority ← keyAt 1
    createAccount 0 1 lamports space owner authority
  -- SIMD-0312: the destination may already hold lamports; a funding
  -- account is only needed when this instruction transfers lamports.
  | .createAccountAllowPrefund lamports space owner =>
    if !env.allowPrefund then throw .invalidInstructionData
    let fromIdx ← if lamports > 0 then do requireAccts 2; pure 1 else do requireAccts 1; pure 0
    let to ← keyAt 0
    let _ ← acctAt 0
    allocateAndAssign 0 space owner to
    if lamports > 0 then transfer lamports fromIdx 0
  | .assign owner =>
    requireAccts 1
    let _ ← acctAt 0
    assign 0 owner (← keyAt 0)
  | .transfer lamports =>
    requireAccts 2
    transfer lamports 0 1
  | .createAccountWithSeed base seed lamports space owner =>
    requireAccts 2
    let to ← keyAt 1
    verifySeedAddress to base seed owner
    createAccount 0 1 lamports space owner base
  | .advanceNonceAccount => advanceNonce env
  | .withdrawNonceAccount lamports => withdrawNonce env lamports
  | .initializeNonceAccount authority => initializeNonce env authority
  | .authorizeNonceAccount authority => authorizeNonce authority
  | .allocate space =>
    requireAccts 1
    let _ ← acctAt 0
    allocate 0 space (← keyAt 0)
  | .allocateWithSeed base seed space owner =>
    requireAccts 1
    let _ ← acctAt 0
    verifySeedAddress (← keyAt 0) base seed owner
    allocateAndAssign 0 space owner base
  | .assignWithSeed base seed owner =>
    requireAccts 1
    let _ ← acctAt 0
    verifySeedAddress (← keyAt 0) base seed owner
    assign 0 owner base
  | .transferWithSeed lamports fromSeed fromOwner =>
    requireAccts 3
    if !(← isSigner 1) then throw .missingRequiredSignature
    let base ← keyAt 1
    let derived ← createWithSeed base fromSeed fromOwner
    if derived ≠ (← keyAt 0) then custom errAddressWithSeedMismatch
    transferVerified lamports 0 2
  | .upgradeNonceAccount => upgradeNonce

/-- `DEFAULT_COMPUTE_UNITS` of the system program. -/
def computeUnits : Nat := 150

end System
end Svm
