import Svm.Proof.Canonical
import Svm.Spec.Txn.Wire

/-!
# The transaction wire format

The message codecs and the packet parser built on them, restated as they were
written by hand before codecs (`Hand.Wire`): `message_eq` and `parse_eq`.  The
parser accepts only canonical messages, so `verify` never rejects a packet as
noncanonical: `verify_ne_noncanonical`.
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

/-! ## Only canonical messages parse

Both message codecs read only their own encodings (`oldMessage_exact`,
`v1Message_exact`), so the bytes a parsed packet signs are the encoding of its
transaction (`parse_canonical`) and `verify`'s comparison never fails
(`verify_ne_noncanonical`). -/
theorem indices_exact : indices.Exact :=
  map_exact (sized_exact compactU16_exact) fun x => by
    cases x; simp [Array.map_map, Function.comp_def]

theorem instr_exact : instr.Exact := by
  intro r ix r' h
  simp only [instr, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, Option.bind_eq_some_iff] at h
  obtain ⟨w1, h1, w2, h2, w3, h3, he⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b1, p1, e1⟩ := uint_exact 1 r w1.1 w1.2 h1
  obtain ⟨b2, p2, e2⟩ := filter_exact indices_exact _ w1.2 w2.1 w2.2 h2
  obtain ⟨b3, p3, e3⟩ := sized_exact compactU16_exact w2.2 w3.1 w3.2 h3
  refine ⟨b3.trans (b2.trans b1), Nat.le_trans (Nat.le_trans p1 p2) p3, ?_⟩
  simp only [instr, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc, ByteArray.append_empty]
  rw [show u8 = uint 1 from rfl, e1, e2, e3, b2, b1, join p2 p3, join p1 (Nat.le_trans p2 p3)]

theorem lookup_exact : lookup.Exact := by
  refine filter_exact ?_ _
  intro r l r' h
  simp only [record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, Option.bind_eq_some_iff] at h
  obtain ⟨w1, h1, w2, h2, w3, h3, he⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b1, p1, e1⟩ := key_exact r w1.1 w1.2 h1
  obtain ⟨b2, p2, e2⟩ := indices_exact w1.2 w2.1 w2.2 h2
  obtain ⟨b3, p3, e3⟩ := indices_exact w2.2 w3.1 w3.2 h3
  refine ⟨b3.trans (b2.trans b1), Nat.le_trans (Nat.le_trans p1 p2) p3, ?_⟩
  simp only [record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc, ByteArray.append_empty]
  rw [e1, e2, e3, b2, b1, join p2 p3, join p1 (Nat.le_trans p2 p3)]

theorem oldVersion_exact : oldVersion.Exact := by
  intro r vn r' h
  simp only [oldVersion, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨w1, h1, h⟩ := h
  obtain ⟨b1, p1, e1⟩ := uint_exact 1 r w1.1 w1.2 h1
  split at h
  · rename_i h128
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨w2, h2, he⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨b2, p2, e2⟩ := uint_exact 1 w1.2 w2.1 w2.2 h2
    refine ⟨b2.trans b1, Nat.le_trans p1 p2, ?_⟩
    show (if TxnVersion.v0 = TxnVersion.v0 then u8.enc 128 else .empty) ++ u8.enc w2.1 = _
    rw [show (if TxnVersion.v0 = TxnVersion.v0 then u8.enc 128 else ByteArray.empty) = u8.enc 128 from rfl, ← h128]
    change Bytes.le 1 w1.1 = _ at e1
    change Bytes.le 1 w1.1 ++ Bytes.le 1 w2.1 = _
    rw [e1, show Bytes.le 1 w2.1 = _ from e2, b1, join p1 p2]
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨b1, p1, ?_⟩
    show (if TxnVersion.legacy = TxnVersion.v0 then u8.enc 128 else .empty) ++ u8.enc w1.1 = _
    rw [show (if TxnVersion.legacy = TxnVersion.v0 then u8.enc 128 else ByteArray.empty) = ByteArray.empty from rfl,
      ByteArray.empty_append]
    exact e1

/-- What the version prefix reads: never a v1 message. -/
theorem oldVersion_not_v1 {r : Rd} {v : TxnVersion} {n : Nat} {r' : Rd} (h : oldVersion.dec r = some ((v, n), r')) :
    v ≠ .v1 := by
  simp only [oldVersion, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨w1, -, h⟩ := h
  split at h
  · rw [Option.bind_eq_some_iff] at h
    obtain ⟨w2, -, he⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1.1]; decide
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1.1]; decide

theorem oldMessage_exact : oldMessage.Exact := by
  intro r tx r' h
  simp only [oldMessage, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, Option.bind_eq_some_iff] at h
  obtain ⟨⟨⟨ver, ns⟩, r1⟩, h1, h⟩ := h
  dsimp only at h
  obtain ⟨w2, h2, w3, h3, w4, h4, w5, h5, w6, h6, w7, h7, he⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b1, p1, e1⟩ := oldVersion_exact r _ _ h1
  obtain ⟨b2, p2, e2⟩ := uint_exact 1 _ _ _ h2
  obtain ⟨b3, p3, e3⟩ := uint_exact 1 _ _ _ h3
  obtain ⟨b4, p4, e4⟩ := shortVec_exact key_exact 64 _ _ _ h4
  obtain ⟨b5, p5, e5⟩ := bytes_exact 32 _ _ _ h5
  obtain ⟨b6, p6, e6⟩ := shortVec_exact instr_exact 64 _ _ _ h6
  obtain ⟨b7, p7, e7⟩ := ite_exact (shortVec_exact lookup_exact 127) (const_exact #[]) _ _ _ h7
  refine ⟨b7.trans (b6.trans (b5.trans (b4.trans (b3.trans (b2.trans b1))))),
    by omega, ?_⟩
  simp only [oldMessage, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc, ByteArray.append_empty]
  rw [show u8 = uint 1 from rfl, e1, e2, e3, e4, e5, e6]
  erw [e7]
  rw [b6, b5, b4, b3, b2, b1, join p6 p7,
    join p5 (by omega), join p4 (by omega), join p3 (by omega), join p2 (by omega), join p1 (by omega)]

theorem v1Header_exact : v1Header.Exact := prod_exact (uint_exact 1) (prod_exact (uint_exact 1) (uint_exact 2))

/-- A v1 instruction's accounts and data, as written. -/
def bodyBytes (ix : CompiledInstr) : ByteArray := ⟨ix.accounts.map Nat.toUInt8⟩ ++ ix.data

/-- A v1 instruction's header, as written. -/
def header (ix : CompiledInstr) : Nat × Nat × Nat := (ix.programIdx, ix.accounts.size, ix.data.size)


theorem mapM_bodies {f : Nat × Nat × Nat → StateT Rd Option CompiledInstr}
    (hf : ∀ x r ix r', f x r = some (ix, r') →
      r'.b = r.b ∧ r.pos ≤ r'.pos ∧ bodyBytes ix = r.b.extract r.pos r'.pos ∧ header ix = x) :
    ∀ (hs : List (Nat × Nat × Nat)) (r : Rd) (l : List CompiledInstr) (r' : Rd), hs.mapM f r = some (l, r') →
      r'.b = r.b ∧ r.pos ≤ r'.pos ∧ l.foldl (fun b ix => b ++ bodyBytes ix) .empty = r.b.extract r.pos r'.pos ∧
        l.map header = hs
  | [], r, l, r', h => by
    simp only [List.mapM_nil, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | x :: hs, r, l, r', h => by
    simp only [List.mapM_cons, bind, pure, sbind, spure, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨w1, h1, w2, h2, rfl, rfl⟩ := h
    obtain ⟨b1, p1, e1, d1⟩ := hf x r w1.1 w1.2 h1
    obtain ⟨b2, p2, e2, d2⟩ := mapM_bodies hf hs w1.2 w2.1 w2.2 h2
    refine ⟨b2.trans b1, Nat.le_trans p1 p2, ?_, by simp [d1, d2]⟩
    rw [List.foldl_cons, list_foldl_append, e2, ByteArray.empty_append, e1, b1, join p1 p2]

theorem bytes_roundtrip (x : ByteArray) : (⟨(x.data.map UInt8.toNat).map Nat.toUInt8⟩ : ByteArray) = x := by
  cases x; simp [Array.map_map, Function.comp_def]

theorem v1Bodies_exact (headers : Array (Nat × Nat × Nat)) {r : Rd} {ixs : Array CompiledInstr} {r' : Rd}
    (h : (v1Bodies headers).dec r = some (ixs, r')) :
    r'.b = r.b ∧ r.pos ≤ r'.pos ∧ (v1Bodies headers).enc ixs = r.b.extract r.pos r'.pos ∧
      ixs.map header = headers := by
  simp only [v1Bodies] at h
  rw [Array.mapM_eq_mapM_toList, smap, Option.map_eq_some_iff] at h
  obtain ⟨⟨l, r''⟩, hm, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have key := mapM_bodies ?hf headers.toList r l r'' hm
  · obtain ⟨b, p, e, hd⟩ := key
    refine ⟨b, p, ?_, ?_⟩
    · simp only [v1Bodies]
      rw [← Array.foldl_toList]
      exact e
    · rw [← Array.toArray_toList (xs := headers), ← hd]
      simp
  case hf =>
    intro ⟨p, a, d⟩ r ix r' h
    dsimp only at h
    simp only [bind, sbind] at h
    cases h1 : r.take a with
    | none => simp [h1] at h
    | some w1 =>
    cases h2 : w1.2.take d with
    | none => simp [h1, h2] at h
    | some w2 =>
    simp only [h1, h2, Option.bind_some] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, p1, e1⟩ := bytes_exact a r w1.1 w1.2 h1
    obtain ⟨b2, p2, e2⟩ := bytes_exact d w1.2 w2.1 w2.2 h2
    have s1 := take_size h1
    have s2 := take_size h2
    change w1.1 = _ at e1
    change w2.1 = _ at e2
    refine ⟨b2.trans b1, Nat.le_trans p1 p2, ?_, ?_⟩
    · rw [bodyBytes, bytes_roundtrip, e1, e2, b1, join p1 p2]
    · show (p, (w1.1.data.map UInt8.toNat).size, w2.1.size) = (p, a, d)
      rw [Array.size_map, show w1.1.data.size = a from s1, s2]



set_option maxRecDepth 10000 in
/-- An accepted flag word is the flags of the configuration it announces. -/
theorem flags_of_mask : ∀ m < 32, (m % 4 == 0 || m % 4 == 3) = true →
    (if (m &&& 1 != 0) = true then 3 else 0) + (if (m &&& 4 != 0) = true then 4 else 0) +
      (if (m &&& 8 != 0) = true then 8 else 0) + (if (m &&& 16 != 0) = true then 16 else 0) = m := by
  decide

theorem v1Message_exact : v1Message.Exact := by
  intro r tx r' h
  simp only [v1Message, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, Option.bind_eq_some_iff] at h
  obtain ⟨w1, h1, w2, h2, w3, h3, w4, h4, w5, h5, w6, h6, w7, h7, w8, h8, w9, h9, w10, h10, w11, h11, w12, h12,
    w13, h13, w14, h14, w15, h15, he⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b1, p1, e1⟩ := tag_exact (uint_exact 1) 129 _ _ _ h1
  obtain ⟨b2, p2, e2⟩ := uint_exact 1 _ _ _ h2
  obtain ⟨b3, p3, e3⟩ := uint_exact 1 _ _ _ h3
  obtain ⟨b4, p4, e4⟩ := uint_exact 1 _ _ _ h4
  obtain ⟨b5, p5, e5⟩ := filter_exact (uint_exact 4) _ _ _ _ h5
  obtain ⟨b6, p6, e6⟩ := bytes_exact 32 _ _ _ h6
  obtain ⟨b7, p7, e7⟩ := filter_exact (uint_exact 1) _ _ _ _ h7
  obtain ⟨b8, p8, e8⟩ := filter_exact (uint_exact 1) _ _ _ _ h8
  obtain ⟨b9, p9, e9⟩ := many_exact key_exact _ _ _ _ h9
  obtain ⟨b10, p10, e10⟩ := when_exact (uint_exact 8) _ _ _ _ h10
  obtain ⟨b11, p11, e11⟩ := when_exact (uint_exact 4) _ _ _ _ h11
  obtain ⟨b12, p12, e12⟩ := when_exact (uint_exact 4) _ _ _ _ h12
  obtain ⟨b13, p13, e13⟩ := filter_exact (when_exact (uint_exact 4) _) _ _ _ _ h13
  obtain ⟨b14, p14, e14⟩ := many_exact v1Header_exact _ _ _ _ h14
  obtain ⟨b15, p15, e15, hd⟩ := v1Bodies_exact _ h15
  have sk : w9.1.size = w8.1 := many_size h9
  have sh : w14.1.size = w7.1 := many_size h14
  have si : w15.1.size = w7.1 := by rw [← sh, ← hd, Array.size_map]
  obtain ⟨-, hm⟩ := filter_value h5
  obtain ⟨h13', -⟩ := filter_value h13
  have hm' : w5.1 < 32 ∧ (w5.1 % 4 == 0 || w5.1 % 4 == 3) = true := by simpa using hm
  have hflags : (⟨w10.1, w11.1, w12.1, w13.1⟩ : V1Config).flags = w5.1 := by
    simp only [V1Config.flags, when_isSome h10, when_isSome h11, when_isSome h12, when_isSome h13']
    exact flags_of_mask w5.1 hm'.1 hm'.2
  have hh : (w15.1.map fun ix => (ix.programIdx, ix.accounts.size, ix.data.size)) = w14.1 := hd
  refine ⟨by rw [b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1], by omega, ?_⟩
  simp only [v1Message, record_enc, Fields.bind_enc, Fields.field_enc, Fields.pure_enc, ByteArray.append_empty]
  rw [hflags, si, sk, hh, show u8 = uint 1 from rfl, show u32 = uint 4 from rfl, show u64 = uint 8 from rfl]
  have e1' : ((uint 1).tag 129).enc () = r.b.extract r.pos w1.2.pos := e1
  rw [e1', e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
    b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
  simp (disch := omega) only [ByteArray.extract_adjacent]

theorem v1Message_version {r : Rd} {tx : Txn} {r' : Rd} (h : v1Message.dec r = some (tx, r')) :
    tx.version = .v1 := by
  simp only [v1Message, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, he⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  rw [← he.1]

theorem oldMessage_version {r : Rd} {tx : Txn} {r' : Rd} (h : oldMessage.dec r = some (tx, r')) :
    tx.version ≠ .v1 := by
  simp only [oldMessage, record_dec, Fields.bind_dec, Fields.field_dec, Fields.pure_dec, Option.bind_eq_some_iff] at h
  obtain ⟨⟨⟨ver, ns⟩, r1⟩, h1, h⟩ := h
  dsimp only at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, he⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  rw [← he.1]
  exact oldVersion_not_v1 h1

/-- A parsed packet's message bytes are the encoding of its transaction. -/
theorem parse_canonical {raw : ByteArray} {s : Signed} (h : parse raw = some s) : s.txn.messageBytes = s.message := by
  simp only [parse, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, -, -, h⟩ := h
  by_cases hv : w.1 = 129
  · simp only [hv, beq_self_eq_true, ite_true, Option.bind_eq_some_iff, Option.pure_def, Option.bind_some] at h
    obtain ⟨_, -, _, -, ⟨tx, r⟩, hm, _, -, _, -, _, -, hs⟩ := h
    cases Option.some.inj hs
    obtain ⟨-, -, e⟩ := v1Message_exact _ _ _ hm
    show message tx = raw.extract 0 r.pos
    simp only [message, v1Message_version hm, ↓reduceIte]
    exact e
  · simp only [show (w.1 == 129) = false from beq_eq_false_iff_ne.mpr hv, Bool.false_eq_true, ite_false,
      Option.bind_eq_some_iff, Option.pure_def, Option.bind_some] at h
    obtain ⟨_, -, ⟨ss, r⟩, hsig, ⟨tx, stop⟩, hm, _, -, _, -, _, -, hs⟩ := h
    cases Option.some.inj hs
    obtain ⟨b0, -, -⟩ := uint_exact 1 _ _ _ hw
    obtain ⟨b1, -, -⟩ := many_exact (bytes_exact 64) _ _ _ _ hsig
    obtain ⟨-, -, e⟩ := oldMessage_exact _ _ _ hm
    show message tx = raw.extract r.pos stop.pos
    simp only [message, oldMessage_version hm, ↓reduceIte]
    rw [e, b1, b0]

/-- Admission never rejects a packet as noncanonical: the comparison in
`verify` always holds, because the parser accepts only canonical messages. -/
theorem verify_ne_noncanonical (raw : ByteArray) : verify raw ≠ .error .noncanonicalMessage := by
  unfold verify
  split
  · simp
  · rename_i s hs
    simp only [parse_canonical hs, dite_true]
    split <;> simp

end Svm.Wire
