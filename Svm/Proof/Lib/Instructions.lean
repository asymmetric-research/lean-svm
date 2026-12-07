import Svm.Proof.Codec
import Svm.Spec.Program.Vote
import Svm.Spec.Program.LoaderV3
import Svm.Spec.Txn.ComputeBudget

/-!
# Instruction data as bytes

The codec-built instruction decoders (and the system encoder), restated as
they were written out by hand before codecs (`Hand`).  The LEB128 reader and
the vote program's offset reader are `Rd.varint` and `readOffsets`.
-/

namespace Svm.Hand

open Bincode

def systemDecode (data : ByteArray) : Option System.Instruction := do
  let r : Bincode.Rd := { b := data.extract 0 txnMtuV0 }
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

def systemEncode (ix : System.Instruction) : ByteArray :=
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

def loaderDecode (unbound : Bool) (data : ByteArray) : Option LoaderV3.Instruction := do
  let r : Bincode.Rd := { b := if unbound then data else data.extract 0 txnMtuV0 }
  let (tag, r) ← r.u32
  match tag with
  | 0 => return .initializeBuffer
  | 1 =>
    let (offset, r) ← r.u32
    let (n, r) ← r.u64
    let (bytes, _) ← r.take n
    return .write offset bytes
  | 2 => let (n, _) ← r.u64; return .deployWithMaxDataLen n
  | 3 => return .upgrade
  | 4 => return .setAuthority
  | 5 => return .close
  | 6 => let (n, _) ← r.u32; return .extendProgram n
  | 7 => return .setAuthorityChecked
  | 8 => return .migrate
  | 9 => let (n, _) ← r.u32; return .extendProgramChecked n
  | _ => none

def computeBudgetDecode (d : ByteArray) : Option ComputeBudgetInstr :=
  if d.size < 1 then none
  else match (d.get! 0).toNat with
    | 0 => if d.size < 9 then none else some .requestUnitsDeprecated
    | 1 => if d.size < 5 then none else some (.requestHeapFrame (loadLE d 1 4))
    | 2 => if d.size < 5 then none else some (.setComputeUnitLimit (loadLE d 1 4))
    | 3 => if d.size < 9 then none else some (.setComputeUnitPrice (loadLE d 1 8))
    | 4 => if d.size < 5 then none else some (.setLoadedAccountsDataSizeLimit (loadLE d 1 4))
    | _ => none

namespace Vote

open Svm.Vote

def authorize (r : Rd) : Option (Authorize × Rd) := do
  let (kind, r) ← r.u32
  match kind with
  | 0 => return (.voter, r)
  | 1 => return (.withdrawer, r)
  | 2 =>
    let (pk, r) ← r.take blsPubkeySize
    let (proof, r) ← r.take blsProofSize
    return (.voterWithBls pk proof, r)
  | _ => none

def vote (r : Rd) : Option ((Array Nat × ByteArray × Option Nat) × Rd) := do
  let (slots, r) ← Rd.vec 154 (·.u64) r
  let (hash, r) ← r.take 32
  let (ts, r) ← r.optU64
  return ((slots, hash, ts), r)

def lockout (r : Rd) : Option (LandedVote × Rd) := do
  let (slot, r) ← r.u64
  let (confirmations, r) ← r.u32
  return ({ latency := 0, slot, confirmations }, r)

def towerUpdate (r : Rd) : Option (TowerUpdate × Rd) := do
  let (lockouts, r) ← Rd.vec 102 lockout r
  let (root, r) ← r.optU64
  let (hash, r) ← r.take 32
  let (ts, r) ← r.optU64
  return ({ lockouts, root, hash, timestamp := ts }, r)

/-- Lockouts stored as slot offsets from the previous lockout (or the
root); the sums must fit in a `u64`. -/
def readOffsets : Nat → Nat → Array LandedVote → Rd → Option (Array LandedVote × Rd)
  | 0, _, acc, r => some (acc, r)
  | n + 1, slot, acc, r => do
    let (off, r) ← r.varint
    let (confirmations, r) ← r.u8
    let slot := slot + off
    if slot ≥ 2 ^ 64 then none
    readOffsets n slot (acc.push { latency := 0, slot, confirmations }) r

def compactTowerUpdate (r : Rd) : Option (TowerUpdate × Rd) := do
  let (rawRoot, r) ← r.u64
  let root := if rawRoot = 2 ^ 64 - 1 then none else some rawRoot
  let (n, r) ← Rd.compactU16 r
  if n > 616 then none
  let (lockouts, r) ← readOffsets n (root.getD 0) #[] r
  let (hash, r) ← r.take 32
  let (ts, r) ← r.optU64
  return ({ lockouts, root, hash, timestamp := ts }, r)

def commissionKind : Nat → Option CommissionKind
  | 0 => some .inflationRewards
  | 1 => some .blockRevenue
  | _ => none

def decode (data : ByteArray) : Option Instruction := do
  let r : Rd := { b := data.extract 0 txnMtuV0 }
  let (tag, r) ← r.u32
  match tag with
  | 0 =>
    let (node, r) ← r.key
    let (voter, r) ← r.key
    let (withdrawer, r) ← r.key
    let (commission, _) ← r.u8
    return .initializeAccount node voter withdrawer commission
  | 1 =>
    let (key, r) ← r.key
    let (kind, _) ← authorize r
    return .authorize key kind
  | 2 => let ((slots, hash, ts), _) ← vote r; return .vote slots hash ts
  | 3 => let (l, _) ← r.u64; return .withdraw l
  | 4 => return .updateValidatorIdentity
  | 5 => let (c, _) ← r.u8; return .updateCommission c
  | 6 =>
    let ((slots, hash, ts), r) ← vote r
    let _ ← r.take 32
    return .vote slots hash ts
  | 7 => let (kind, _) ← authorize r; return .authorizeChecked kind
  | 8 => let (u, _) ← towerUpdate r; return .updateVoteState u
  | 9 =>
    let (u, r) ← towerUpdate r
    let _ ← r.take 32
    return .updateVoteState u
  | 10 =>
    let (kind, r) ← authorize r
    let (owner, r) ← r.key
    let (seed, r) ← r.str
    let (newAuthority, _) ← r.key
    return .authorizeWithSeed kind owner seed newAuthority
  | 11 =>
    let (kind, r) ← authorize r
    let (owner, r) ← r.key
    let (seed, _) ← r.str
    return .authorizeCheckedWithSeed kind owner seed
  | 12 => let (u, _) ← compactTowerUpdate r; return .updateVoteState u
  | 13 =>
    let (u, r) ← compactTowerUpdate r
    let _ ← r.take 32
    return .updateVoteState u
  | 14 =>
    let (u, r) ← compactTowerUpdate r
    let _ ← r.take 32
    return .towerSync u
  | 15 =>
    let (u, r) ← compactTowerUpdate r
    let (_, r) ← r.take 32
    let _ ← r.take 32
    return .towerSync u
  | 16 =>
    let _ ← r.take (32 + 32 + blsPubkeySize + blsProofSize + 32 + 2 + 32 + 2 + 32)
    return .initializeAccountV2
  | 17 =>
    let (kind, _) ← r.u32
    return .updateCommissionCollector (← commissionKind kind)
  | 18 =>
    let (bps, r) ← r.u16
    let (kind, _) ← r.u32
    return .updateCommissionBps bps (← commissionKind kind)
  | 19 => let _ ← r.u64; return .depositDelegatorRewards
  | 20 => let _ ← r.take 12; return .updateLocation
  | _ => none

end Vote

end Svm.Hand

namespace Svm

open Bincode Codec

theorem System.decode_eq (data : ByteArray) : System.decode data = Hand.systemDecode data := by
  simp only [System.decode, Hand.systemDecode, Codec.decode, Instruction.codec, variants_dec]
  rw [show u32.dec { b := data.extract 0 txnMtuV0 } = Rd.u32 { b := data.extract 0 txnMtuV0 } from rfl]
  cases Rd.u32 ({ b := data.extract 0 txnMtuV0 } : Rd) with
  | none => rfl
  | some w =>
    obtain ⟨tag, r⟩ := w
    simp only [Option.bind_eq_bind, Option.bind_some]
    match tag with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
      simp only [List.find?, Nat.reduceBEq, prod_dec, key_dec_eq, u64_dec, show str.dec = Rd.str from rfl,
        show unit.dec = fun r => some ((), r) from rfl, Option.map_bind, Option.bind_assoc, Option.bind_some,
        Option.map_some, Option.pure_def, Function.comp_def]
      try rfl
    | k + 14 => simp [List.find?]

theorem System.encode_eq (ix : System.Instruction) : ix.encode = Hand.systemEncode ix := by
  cases ix <;> simp only [Instruction.encode, Hand.systemEncode, Instruction.codec, variants, List.findSome?,
    Option.map_some, Option.map_none, Option.getD_some, prod_enc, str_enc, unit_enc,
    ByteArray.append_empty, ByteArray.append_assoc] <;> rfl

theorem LoaderV3.decode_eq (unbound : Bool) (data : ByteArray) :
    LoaderV3.decode unbound data = Hand.loaderDecode unbound data := by
  simp only [LoaderV3.decode, Hand.loaderDecode, Codec.decode, instrCodec, variants_dec]
  generalize (if unbound then data else data.extract 0 txnMtuV0) = d
  rw [show u32.dec { b := d } = Rd.u32 { b := d } from rfl]
  cases Rd.u32 ({ b := d } : Rd) with
  | none => rfl
  | some w =>
    obtain ⟨tag, r⟩ := w
    simp only [Option.bind_eq_bind, Option.bind_some]
    match tag with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [List.find?, Nat.reduceBEq, prod_dec, u64_dec, u32_dec, sized, Read.bind_apply, Nat.mul_one,
        show unit.dec = fun r => some ((), r) from rfl, Option.map_bind, Option.bind_assoc, Option.bind_some,
        Option.map_some, Option.pure_def, Function.comp_def]
      try rfl
    | k + 10 => simp [List.find?]

theorem ComputeBudgetInstr.decode_eq (d : ByteArray) :
    ComputeBudgetInstr.decode d = Hand.computeBudgetDecode d := by
  simp only [ComputeBudgetInstr.decode, Hand.computeBudgetDecode, Codec.decode, ComputeBudgetInstr.codec,
    variants_dec]
  rw [show ({ b := d } : Rd) = { b := d, pos := 0 } from rfl, show u8 = uint 1 from rfl, uint_dec]
  by_cases h : d.size < 1
  · simp [h]
  · simp only [show ¬ d.size < 0 + 1 by omega, ite_false, Option.bind_some, loadLE, Nat.mul_zero,
      Nat.add_zero, Nat.zero_add]
    generalize (d.get! 0).toNat = t
    match t with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [List.find?, Nat.reduceBEq, uint_dec, show u32 = uint 4 from rfl, show u64 = uint 8 from rfl,
        skip, Option.ite_none_bind, Option.ite_none_map, Option.bind_some, Option.map_some]
      repeat' split
      all_goals first | rfl | (exfalso; omega) | (simp_all; done) | (simp_all; omega)
    | k + 5 => simp [List.find?]

namespace Vote

open Svm.Vote

theorem authorize_dec (r : Rd) : authorizeCodec.dec r = Hand.Vote.authorize r := by
  simp only [authorizeCodec, variants_dec, Hand.Vote.authorize]
  rw [show u32.dec r = Rd.u32 r from rfl]
  cases Rd.u32 r with
  | none => rfl
  | some w =>
    obtain ⟨tag, r⟩ := w
    simp only [Option.bind_eq_bind, Option.bind_some]
    match tag with
    | 0 | 1 | 2 =>
      simp only [List.find?, Nat.reduceBEq, prod_dec, show unit.dec = fun r => some ((), r) from rfl,
        bytes_dec, Option.bind_assoc, Option.bind_some, Option.pure_def]
      try rfl
    | k + 3 => simp [List.find?]

theorem commissionKind_dec (r : Rd) :
    commissionKindCodec.dec r = (Rd.u32 r).bind fun w => (Hand.Vote.commissionKind w.1).map fun c => (c, w.2) := by
  simp only [commissionKindCodec, variants_dec]
  rw [show u32.dec r = Rd.u32 r from rfl]
  cases Rd.u32 r with
  | none => rfl
  | some w =>
    obtain ⟨tag, r⟩ := w
    simp only [Option.bind_some]
    match tag with
    | 0 | 1 => rfl
    | k + 2 => simp [List.find?, Hand.Vote.commissionKind]

theorem towerUpdate_dec : towerUpdateCodec.dec = Hand.Vote.towerUpdate := by
  funext r
  simp only [towerUpdateCodec, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, vec_dec,
    timestampCodec, option_u64_dec, bytes_dec, Hand.Vote.towerUpdate, Option.bind_eq_bind, Option.pure_def]
  rfl

/-- `n + 1` items: the first, then `n` more. -/
theorem many_front (f : Rd → Option (α × Rd)) : ∀ (n : Nat) (r : Rd),
    Rd.many f (n + 1) r = (f r).bind fun w => (Rd.many f n w.2).map fun w' => (#[w.1] ++ w'.1, w'.2)
  | 0, r => by
    simp only [Rd.many, Read.bind_apply, Read.pure_apply, Option.bind_some]
    cases f r <;> simp
  | n + 1, r => by
    rw [show Rd.many f (n + 1 + 1) r = (Rd.many f (n + 1) r).bind fun w => (f w.2).bind fun w' => some (w.1.push w'.1, w'.2) from rfl,
      many_front f n r]
    cases f r with
    | none => rfl
    | some w =>
      simp only [Option.bind_some]
      rw [show Rd.many f (n + 1) w.2 = (Rd.many f n w.2).bind fun w' => (f w'.2).bind fun y => some (w'.1.push y.1, y.2) from rfl,
        Option.bind_map, Option.map_bind]
      congr 1; funext w'
      simp only [Function.comp_apply]
      cases f w'.2 with
      | none => rfl
      | some y => simp only [Option.bind_some, Option.map_some, Array.append_push]

private theorem lockouts_acc (l : List (Nat × Nat)) (acc : Array LandedVote) (p : Nat) :
    (l.foldl (fun (s : Array LandedVote × Nat) x => (s.1.push ⟨0, s.2 + x.1, x.2⟩, s.2 + x.1)) (acc, p)).1 =
      acc ++ (l.foldl (fun (s : Array LandedVote × Nat) x => (s.1.push ⟨0, s.2 + x.1, x.2⟩, s.2 + x.1)) (#[], p)).1 := by
  induction l generalizing acc p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (#[].push _)]
    simp

private theorem lockoutsOf_toList (base : Nat) (offs : Array (Nat × Nat)) : lockoutsOf base offs =
    (offs.toList.foldl (fun (s : Array LandedVote × Nat) x => (s.1.push ⟨0, s.2 + x.1, x.2⟩, s.2 + x.1)) (#[], base)).1 := by
  rw [lockoutsOf, ← Array.foldl_toList]

theorem lockoutsOf_front (base off c : Nat) (rest : Array (Nat × Nat)) :
    lockoutsOf base (#[(off, c)] ++ rest) = #[⟨0, base + off, c⟩] ++ lockoutsOf (base + off) rest := by
  rw [lockoutsOf_toList, lockoutsOf_toList, Array.toList_append,
    show (#[(off, c)] : Array (Nat × Nat)).toList = [(off, c)] from rfl]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [lockouts_acc]
  rfl

/-- The hand-written reader reads every offset first and then checks the slots. -/
theorem readOffsets_eq (base n : Nat) (acc : Array LandedVote) (r : Rd) : Hand.Vote.readOffsets n base acc r =
      ((many n (varint.prod u8)).dec r).bind fun w =>
        if (lockoutsOf base w.1).all (·.slot < 2 ^ 64) then some (acc ++ lockoutsOf base w.1, w.2) else none := by
  induction n generalizing base acc r with
  | zero => simp [Hand.Vote.readOffsets, many, Rd.many, lockoutsOf]
  | succ n ih =>
    show _ = ((Rd.many (varint.prod u8).dec (n + 1) r).bind _)
    rw [many_front, Hand.Vote.readOffsets]
    simp only [prod_dec, show varint.dec = Rd.varint from rfl, show u8.dec = Rd.u8 from rfl, Option.bind_eq_bind,
      Option.bind_assoc]
    cases Rd.varint r with
    | none => rfl
    | some w1 =>
      simp only [Option.bind_some]
      cases w1.2.u8 with
      | none => rfl
      | some w2 =>
        simp only [Option.bind_some, Option.bind_map, Function.comp_def, lockoutsOf_front, Array.all_append]
        have one : ∀ (x : LandedVote), (#[x].all fun l => decide (l.slot < 2 ^ 64)) = decide (x.slot < 2 ^ 64) :=
          fun x => by simp
        simp only [one]
        by_cases hs : base + w1.1 ≥ 2 ^ 64
        · simp only [hs, ite_true, Option.bind_none, show decide (base + w1.1 < 2 ^ 64) = false by simp; omega,
            Bool.false_and, Bool.false_eq_true, ite_false]
          cases Rd.many (varint.prod u8).dec n w2.2 <;> rfl
        · simp only [hs, ite_false]
          rw [ih]
          simp only [show (many n (varint.prod u8)).dec = Rd.many (varint.prod u8).dec n from rfl,
            show decide (base + w1.1 < 2 ^ 64) = true by simp; omega, Bool.true_and]
          congr 1; funext w
          simp only [Array.push_eq_append, Array.append_assoc]

/-- The offsets codec reads what the hand-written offset reader reads. -/
theorem offsetsCodec_dec (base n : Nat) : (offsetsCodec base n).dec = Hand.Vote.readOffsets n base #[] := by
  funext r
  rw [readOffsets_eq]
  simp only [offsetsCodec, map_dec, filter_dec, Option.map_bind]
  congr 1; funext w
  simp only [Function.comp_apply]
  split <;> simp

theorem compactTowerUpdate_dec : compactTowerUpdateCodec.dec = Hand.Vote.compactTowerUpdate := by
  funext r
  simp only [compactTowerUpdateCodec, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, map_dec,
    filter_dec, timestampCodec, option_u64_dec, bytes_dec, offsetsCodec_dec, Hand.Vote.compactTowerUpdate,
    Option.bind_eq_bind,
    Option.bind_assoc, Option.bind_some, Option.bind_map, Option.pure_def, Function.comp_def, Option.ite_bind,
    Option.bind_none, decide_eq_true_eq, gt_iff_lt, show ∀ n : Nat, (n > 616) = ¬ (n ≤ 616) from
      fun n => propext Nat.not_le.symm, ite_not]
  rfl

/-- Two 32-byte skips are one 64-byte skip. -/
theorem take_split_const (r : Rd) (c : Option α) :
    ((r.take 64).bind fun _ => c) = (r.take 32).bind fun a => (a.2.take 32).bind fun _ => c := by
  obtain ⟨b, pos⟩ := r
  simp only [Rd.take_eq]
  by_cases h1 : b.size < pos + 32
  · simp [h1, show b.size < pos + 64 by omega]
  · by_cases h2 : b.size < pos + 64 <;> simp [h1, h2, Rd.take_eq, Nat.add_assoc]

/-- A `u64` read for its length alone is an eight-byte skip. -/
theorem u64_bind_const (r : Rd) (c : Option α) : (r.u64.bind fun _ => c) = (r.take 8).bind fun _ => c := by
  rw [Rd.u64, Rd.uint_eq_take]
  cases r.take 8 <;> rfl

theorem vote_dec : voteCodec.dec = Hand.Vote.vote := by
  funext r
  simp only [voteCodec, prod_dec, vec_dec, timestampCodec, option_u64_dec, bytes_dec, u64_dec, Hand.Vote.vote,
    Option.bind_eq_bind, Option.bind_assoc, Option.bind_some, Option.pure_def]

end Vote

theorem Vote.decodeInstr_eq (data : ByteArray) : Vote.decodeInstr data = Hand.Vote.decode data := by
  simp only [Vote.decodeInstr, Hand.Vote.decode, Codec.decode, Vote.instrCodec, variants_dec]
  rw [show u32.dec { b := data.extract 0 txnMtuV0 } =
    Rd.u32 { b := data.extract 0 txnMtuV0 } from rfl]
  cases Rd.u32 ({ b := data.extract 0 txnMtuV0 } : Rd) with
  | none => rfl
  | some w =>
    obtain ⟨tag, r⟩ := w
    simp only [Option.bind_eq_bind, Option.bind_some]
    match tag with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
      simp only [List.find?, Nat.reduceBEq, prod_dec, key_dec_eq, u64_dec, show u8.dec = Rd.u8 from rfl,
        show u16.dec = Rd.u16 from rfl, show str.dec = Rd.str from rfl, followedBy_dec,
        show unit.dec = fun r => some ((), r) from rfl, skip_dec_take, Vote.authorize_dec, Vote.commissionKind_dec,
        Vote.towerUpdate_dec, Vote.compactTowerUpdate_dec, Vote.vote_dec, Option.map_bind, Option.bind_assoc,
        Option.bind_some, Option.map_some, Option.pure_def, Function.comp_def, Option.bind_map,
        Vote.take_split_const, Vote.u64_bind_const]
      try rfl
    | k + 21 => simp [List.find?]

end Svm
