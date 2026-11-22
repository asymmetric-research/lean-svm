import Svm.Proof.Codec
import Svm.Spec.Txn.Wire

/-!
# The transaction wire format

The message codecs and the packet parser built on them, restated as they were
written by hand before codecs (`Hand.Wire`): `message_eq` and `parse_eq`.
-/

namespace Svm.Hand.Wire

open Svm Bincode
open Svm.Bytes (le)

def short (n : Nat) : ByteArray :=
  if n < 128 then le 1 n
  else if n < 16384 then le 1 (n ||| 128) ++ le 1 (n >>> 7)
  else le 1 (n ||| 128) ++ le 1 ((n >>> 7) ||| 128) ++ le 1 (n >>> 14)

def concat (xs : Array α) (f : α → ByteArray) : ByteArray :=
  xs.foldl (fun acc x => acc ++ f x) .empty

def indices (xs : Array Nat) : ByteArray := ⟨xs.map Nat.toUInt8⟩

def sized (b : ByteArray) := short b.size ++ b

def message (tx : Txn) : ByteArray := Id.run do
  let header := le 1 tx.numSignatures ++ le 1 tx.numReadonlySigned ++ le 1 tx.numReadonlyUnsigned
  let keys := concat tx.staticKeys (·.bytes)
  if tx.version = .v1 then
    let c := tx.v1
    let opts := [(c.priorityFee, 3, 8), (c.computeUnitLimit, 4, 4),
      (c.loadedAccountsDataSizeLimit, 8, 4), (c.heapSize, 16, 4)]
    let (mask, values) := opts.foldl (init := (0, ByteArray.empty)) fun (m, b) (v, bit, n) =>
      match v with | none => (m, b) | some x => (m + bit, b ++ le n x)
    return le 1 129 ++ header ++ le 4 mask ++ tx.recentBlockhash ++ le 1 tx.instrs.size
      ++ le 1 tx.staticKeys.size ++ keys ++ values ++ concat tx.instrs (fun ix =>
        le 1 ix.programIdx ++ le 1 ix.accounts.size ++ le 2 ix.data.size)
      ++ concat tx.instrs (fun ix => indices ix.accounts ++ ix.data)
  let v0 := tx.version = .v0
  return (if v0 then le 1 128 else .empty) ++ header ++ short tx.staticKeys.size ++ keys
    ++ tx.recentBlockhash ++ short tx.instrs.size ++ concat tx.instrs (fun ix =>
      le 1 ix.programIdx ++ sized (indices ix.accounts) ++ sized ix.data)
    ++ (if v0 then short tx.lookups.size ++ concat tx.lookups (fun l =>
        l.key.bytes ++ sized (indices l.writable) ++ sized (indices l.readonly)) else .empty)

abbrev Read := StateT Rd Option
def take (n : Nat) : Read ByteArray := fun r => r.take n
def seqN (n : Nat) (f : Read α) : Read (Array α) := Rd.many f n
def vec (limit : Nat) (f : Read α) : Read (Array α) := do
  let n ← Rd.compactU16
  guard (n ≤ limit)
  seqN n f
def field : Read ByteArray := do take (← Rd.compactU16)

def readOld (n : Nat) : Read Txn := do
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

def readV1 (n : Nat) : Read Txn := do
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

def parse (raw : ByteArray) : Option Svm.Wire.Signed := do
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
      pure (Svm.Wire.Signed.mk tx msg ss, r.pos)
    else do
      let (ss, r) ← sigs r
      let (tx, stop) ← readOld n r
      pure (Svm.Wire.Signed.mk tx (raw.extract r.pos stop.pos) ss, stop.pos)
  let tx := signed.txn
  let total := tx.lookups.foldl (fun k l => k + l.writable.size + l.readonly.size) tx.staticKeys.size
  guard (endPos = raw.size ∧ tx.numReadonlySigned < n ∧ n + tx.numReadonlyUnsigned ≤ tx.staticKeys.size
    ∧ total ≤ 64)
  guard (tx.instrs.all fun ix => ix.programIdx > 0 && ix.programIdx < tx.staticKeys.size &&
    ix.accounts.all (· < total))
  return signed

end Svm.Hand.Wire

namespace Svm.Wire

open Bincode Codec
open Svm.Bytes (le)

theorem compactU16_enc : compactU16.enc = Hand.Wire.short := rfl

theorem sized_enc (x : ByteArray) : (sized compactU16 1).enc x = Hand.Wire.sized x := by
  simp only [sized, Nat.div_one]; rfl

theorem indices_enc (xs : Array Nat) : indices.enc xs = Hand.Wire.sized (Hand.Wire.indices xs) := by
  simp only [indices, map_enc]; rw [sized_enc]; rfl

theorem instr_enc (ix : CompiledInstr) : instr.enc ix =
    le 1 ix.programIdx ++ Hand.Wire.sized (Hand.Wire.indices ix.accounts) ++ Hand.Wire.sized ix.data := by
  simp only [instr, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc, show ∀ c p, (filter c p).enc = c.enc from
    fun _ _ => rfl, indices_enc, sized_enc, ByteArray.append_empty, ByteArray.append_assoc]
  rfl

theorem lookup_enc (l : TableLookup) : lookup.enc l =
    l.key.bytes ++ Hand.Wire.sized (Hand.Wire.indices l.writable) ++ Hand.Wire.sized (Hand.Wire.indices l.readonly) := by
  simp only [lookup, show ∀ c p, (filter c p).enc = c.enc from fun _ _ => rfl, record_enc, Fields.bind_enc,
    Fields.field_enc, Fields.pure_enc, indices_enc, ByteArray.append_empty, ByteArray.append_assoc]
  rfl

theorem message_eq (tx : Txn) : message tx = Hand.Wire.message tx := by
  unfold message Hand.Wire.message
  have hk : (fun b (x : Pubkey) => b ++ key.enc x) = fun b x => b ++ x.bytes := rfl
  by_cases hv : tx.version = .v1
  · simp only [hv, ite_true, Id.run]
    simp only [v1Message, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc, tag, map_enc,
      show ∀ c p, (filter c p).enc = c.enc from fun _ _ => rfl, many, v1Bodies, v1Header, prod_enc, hk,
      Array.foldl_map, Hand.Wire.concat, Hand.Wire.indices, List.foldl_cons, List.foldl_nil, V1Config.flags,
      ByteArray.append_empty, ByteArray.append_assoc]
    generalize tx.v1 = c
    obtain ⟨pf, cu, ld, hs⟩ := c
    cases pf <;> cases cu <;> cases ld <;> cases hs <;>
      simp [when, ByteArray.append_assoc] <;> rfl
  · simp only [hv, ite_false, Id.run]
    by_cases h0 : tx.version = .v0
    · simp only [h0, ite_true, oldMessage, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc,
        oldVersion, shortVec, many, instr_enc, lookup_enc, hk, Hand.Wire.concat, compactU16_enc,
        ByteArray.append_empty, ByteArray.append_assoc]
      rfl
    · simp only [h0, ite_false, oldMessage, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc,
        oldVersion, shortVec, many, instr_enc, hk, Hand.Wire.concat, compactU16_enc, const,
        ByteArray.append_empty, ByteArray.empty_append, ByteArray.append_assoc]
      rfl

section
variable {α β : Type}

theorem sbind (x : StateT Rd Option α) (f : α → StateT Rd Option β) (r : Rd) :
    StateT.bind x f r = (x r).bind fun w => f w.1 w.2 := by
  show (x r >>= fun p => f p.1 p.2) = _
  rfl

theorem spure (a : α) (r : Rd) : (StateT.pure a : StateT Rd Option α) r = some (a, r) := rfl
theorem sfail (r : Rd) : (StateT.failure : StateT Rd Option α) r = none := rfl
theorem ite_app {c : Prop} [Decidable c] (x y : StateT Rd Option α) (r : Rd) :
    (if c then x else y) r = if c then x r else y r := by
  split <;> rfl
end

theorem shortVec_dec (max : Nat) (c : Codec α) : (shortVec max c).dec = Hand.Wire.vec max c.dec := by
  funext r
  simp only [shortVec, Hand.Wire.vec, Hand.Wire.seqN, bind, pure, guard, failure, sbind, spure, sfail, ite_app]
  show ((Rd.compactU16 r).bind fun w => _) = (Rd.compactU16 r).bind fun w => _
  congr 1; funext w
  by_cases h : w.1 ≤ max
  · simp [h, show ¬ max < w.1 by omega]
  · simp [h, show max < w.1 by omega]

theorem field_dec : (sized compactU16 1).dec = Hand.Wire.field := by
  funext r
  simp only [sized, Hand.Wire.field, Hand.Wire.take, bind, sbind, Nat.mul_one]
  rfl

theorem instr_dec : instr.dec = (StateT.bind Rd.u8 fun p => StateT.bind Hand.Wire.field fun accts =>
    StateT.bind (if accts.size ≤ 255 then StateT.pure () else StateT.failure) fun _ =>
    StateT.bind Hand.Wire.field fun d =>
    StateT.pure ({ programIdx := p, accounts := accts.data.map UInt8.toNat, data := d } : CompiledInstr)) := by
  funext r
  simp only [instr, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, indices, filter_dec, map_dec,
    field_dec, u8_dec, sbind, spure, sfail, ite_app, Option.bind_assoc, Option.bind_map,
    Function.comp_def, Array.size_map]
  cases Rd.u8 r with
  | none => rfl
  | some w =>
    simp only [Option.bind_some]
    cases Hand.Wire.field w.2 with
    | none => rfl
    | some w' =>
      simp only [Option.bind_some]
      by_cases h : w'.1.size ≤ 255
      · have h' : w'.1.data.size ≤ 255 := h
        simp only [h, h', decide_true, ite_true, Option.bind_some]
      · have h' : ¬ w'.1.data.size ≤ 255 := h
        simp only [h, h', decide_false, ite_false, Option.bind_none, Bool.false_eq_true]

theorem lookup_dec : lookup.dec = (StateT.bind Rd.key fun k => StateT.bind Hand.Wire.field fun w =>
    StateT.bind Hand.Wire.field fun r =>
    StateT.bind (if w.size + r.size > 0 then StateT.pure () else StateT.failure) fun _ =>
    StateT.pure ({ key := k, writable := w.data.map UInt8.toNat, readonly := r.data.map UInt8.toNat } :
      TableLookup)) := by
  funext r
  simp only [lookup, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, indices, filter_dec, map_dec,
    field_dec, key_dec_eq, sbind, spure, sfail, ite_app, Option.bind_assoc, Option.bind_map,
    Function.comp_def]
  cases Rd.key r with
  | none => rfl
  | some w =>
    simp only [Option.bind_some]
    cases Hand.Wire.field w.2 with
    | none => rfl
    | some w' =>
      simp only [Option.bind_some]
      cases Hand.Wire.field w'.2 with
      | none => rfl
      | some w'' =>
        simp only [Option.bind_some, Array.size_map]
        by_cases h : w'.1.size + w''.1.size > 0
        · have h' : w'.1.data.size + w''.1.data.size > 0 := h
          simp only [h, h', decide_true, ite_true, Option.bind_some]
        · have h' : ¬ w'.1.data.size + w''.1.data.size > 0 := h
          simp only [h, h', decide_false, ite_false, Option.bind_none, Bool.false_eq_true]

theorem bind_none_right (x : Option α) : (x.bind fun _ => (none : Option β)) = none := by
  cases x <;> rfl

theorem readOld_eq (n : Nat) (r : Rd) :
    Hand.Wire.readOld n r = (oldMessage.dec r).bind fun w => if w.1.numSignatures = n then some w else none := by
  simp only [Hand.Wire.readOld, bind, pure, guard, failure, sbind, spure, sfail, ite_app, Hand.Wire.take]
  simp only [oldMessage, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, oldVersion, u8_dec,
    key_dec_eq, bytes_dec, shortVec_dec, instr_dec, Option.bind_eq_bind, Option.pure_def, Option.bind_assoc]
  cases Rd.u8 r with
  | none => rfl
  | some w =>
    simp only [Option.bind_some]
    by_cases h128 : w.1 = 128
    · simp only [h128, ite_true]
      cases Rd.u8 w.2 with
      | none => rfl
      | some w' =>
        simp only [Option.bind_some, ite_true, shortVec_dec, lookup_dec]
        by_cases hn : w'.1 = n
        · subst hn
          simp only [ite_true, Option.bind_some]
        · simp only [hn, ite_false, Option.bind_none, bind_none_right]
    · simp only [h128, ite_false, Option.bind_some, const, reduceCtorEq]
      by_cases hn : w.1 = n
      · subst hn
        simp only [ite_true, Option.bind_some]
      · simp only [hn, ite_false, Option.bind_none, bind_none_right]

theorem smap (f : α → β) (x : StateT Rd Option α) (r : Rd) :
    (f <$> x) r = (x r).map fun w => (f w.1, w.2) := by
  show (x r >>= fun p => pure (f p.1, p.2)) = _
  cases x r <;> rfl

theorem v1Header_dec : v1Header.dec =
    (StateT.bind Rd.u8 fun a => StateT.bind Rd.u8 fun b => StateT.bind Rd.u16 fun c =>
      (StateT.pure (a, b, c) : StateT Rd Option (Nat × Nat × Nat))) := by
  funext r
  simp only [v1Header, prod_dec, u8_dec, sbind, spure, Option.bind_assoc, Option.bind_some]
  rfl

theorem ite_some_bind (c : Prop) [Decidable c] (x : α) (f : α → Option β) :
    (if c then some x else none).bind f = if c then f x else none := by
  by_cases h : c <;> simp [h]

theorem readV1_eq (r : Rd) : v1Message.dec r =
    (Rd.u8 r).bind fun w => if w.1 = 129 then (Rd.u8 w.2).bind fun w' => Hand.Wire.readV1 w'.1 w'.2 else none := by
  simp only [v1Message, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, tag_dec, filter_dec, u8_dec,
    Option.bind_assoc]
  cases Rd.u8 r with
  | none => rfl
  | some w =>
    simp only [Option.bind_some]
    by_cases h129 : w.1 = 129
    · simp only [h129, beq_self_eq_true, ite_true, Option.bind_some]
      cases Rd.u8 w.2 with
      | none => rfl
      | some wn =>
        simp only [Option.bind_some, Hand.Wire.readV1, bind, pure, guard, failure, sbind, spure, sfail, ite_app,
          smap, Hand.Wire.take, Hand.Wire.seqN, many, bytes_dec, key_dec_eq, u32_dec, u64_dec, when, v1Header_dec,
          v1Bodies, ite_some_bind]
        refine congrArg _ (funext fun rs => ?_)
        refine congrArg _ (funext fun ru => ?_)
        refine congrArg _ (funext fun mask => ?_)
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, ite_not]
        split
        · refine congrArg _ (funext fun h => ?_)
          refine congrArg _ (funext fun ni => ?_)
          by_cases hni : ni.1 ≤ 64
          · simp only [hni, true_and, ite_true]
            refine congrArg _ (funext fun nk => ?_)
            split
            · refine congrArg _ (funext fun keys => ?_)
              refine congrArg _ (funext fun o1 => ?_)
              refine congrArg _ (funext fun o2 => ?_)
              refine congrArg _ (funext fun o3 => ?_)
              refine congrArg _ (funext fun o4 => ?_)
              obtain ⟨v4, s4⟩ := o4
              cases v4 with
              | none =>
                simp only [sbind, spure, ite_true]
                rfl
              | some hp =>
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, sbind, spure, sfail, ite_app,
                  ite_some_bind, and_assoc]
                split
                · rfl
                · rfl
            · rfl
          · simp only [hni, false_and, ite_false, bind_none_right]
        · rfl
    · simp [h129]

theorem sigs_dec (n : Nat) : (many n (bytes 64)).dec = Hand.Wire.seqN n (Hand.Wire.take 64) := rfl

theorem parse_eq (raw : ByteArray) : parse raw = Hand.Wire.parse raw := by
  unfold parse Hand.Wire.parse
  simp only [readV1_eq, readOld_eq, sigs_dec, Option.bind_eq_bind, Option.pure_def]
  cases (⟨raw, 0⟩ : Rd).u8 with
  | none => rfl
  | some w =>
    simp only [Option.bind_some]
    by_cases hv : w.1 = 129
    · simp only [hv, beq_self_eq_true, ite_true]
      cases w.2.u8 with
      | none => rfl
      | some wn => simp only [Option.bind_some]
    · simp only [hv, ite_false, Option.bind_assoc, guard, failure, pure,
        show (w.1 == 129) = false from beq_eq_false_iff_ne.mpr hv, Bool.false_eq_true, ite_some_bind]

end Svm.Wire
