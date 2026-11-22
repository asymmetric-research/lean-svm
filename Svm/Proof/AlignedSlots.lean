import Svm.Proof.RecordWriteback

/-! A single walk determines which full aligned record belongs to each physical
transaction slot. Its offsets depend only on the instruction indices and the
original data lengths retained by the loader. -/

namespace Svm.AlignedInput

structure RecordCursor where
  next : Nat := 8
  seen : Array Nat := #[]
  offset : Nat → Option Nat := fun _ => none

def RecordCursor.advance (c : RecordCursor) (slot originalSize : Nat) : RecordCursor :=
  if c.seen.contains slot then {c with next := c.next + 8}
  else
    { next := nextRecord c.next originalSize, seen := c.seen.push slot
      offset := fun j => if j = slot then some c.next else c.offset j }

def RecordCursor.position (instr : InstrInfo) (pre : Array Nat) (c : RecordCursor) (i : Nat) :=
  c.advance instr.accounts[i]!.indexInTxn pre[i]!

/-- Positions preceding `i`, walked using the lengths retained at serialization. -/
def RecordCursor.before (instr : InstrInfo) (pre : Array Nat) (i : Nat) : RecordCursor :=
  (List.range' 0 i).foldl (position instr pre) {}

theorem RecordCursor.before_succ (instr : InstrInfo) (pre : Array Nat) (i : Nat) :
    before instr pre (i+1) = (before instr pre i).advance instr.accounts[i]!.indexInTxn pre[i]! := by
  unfold before
  rw [← List.range'_append_1 (s := 0) (m := i) (n := 1), List.foldl_append]
  simp [position]

/-- Filling a length at or after the cursor cannot change offsets already visited. -/
theorem RecordCursor.before_set (instr : InstrInfo) (pre : Array Nat) {i j : Nat} (later : i ≤ j) (n : Nat) :
    before instr (pre.set! j n) i = before instr pre i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [before_succ, before_succ, ih (by omega), Array.getElem!_set!_ne _ _ _ _ (by omega : j ≠ i)]

/-- Byte offset of the first full record of each referenced transaction slot. -/
def recordOffsets (instr : InstrInfo) (pre : Array Nat) : Nat → Option Nat :=
  ((List.range' 0 instr.accounts.size).foldl (RecordCursor.position instr pre) {}).offset

/-- Every instruction argument has a record for its physical slot. This
depends only on the deserializer's cursor, even for a malformed wire index. -/
theorem recordOffsets_has_arg (instr : InstrInfo) (pre : Array Nat) {i : Nat} (hi : i < instr.accounts.size) :
    ∃ p, recordOffsets instr pre instr.accounts[i]!.indexInTxn = some p := by
  let slot (j : Nat) := instr.accounts[j]!.indexInTxn
  have walk (n : Nat) : let c := RecordCursor.before instr pre n
      (∀ k ∈ c.seen, ∃ p, c.offset k = some p) ∧ (∀ j, j < n → slot j ∈ c.seen) := by
    induction n with
    | zero => exact ⟨by simp [RecordCursor.before], by simp⟩
    | succ n ih =>
      obtain ⟨seen, args⟩ := ih
      rw [RecordCursor.before_succ]
      let c := RecordCursor.before instr pre n
      change (∀ k ∈ (c.advance (slot n) pre[n]!).seen, ∃ p, (c.advance (slot n) pre[n]!).offset k = some p) ∧
        ∀ j, j < n+1 → slot j ∈ (c.advance (slot n) pre[n]!).seen
      by_cases mem : slot n ∈ c.seen
      · have yes : c.seen.contains (slot n) = true := by simpa using mem
        simp only [RecordCursor.advance, yes, ite_true]
        refine ⟨seen, fun j hj => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
        · exact mem
        · exact args _ lt
      · have no : c.seen.contains (slot n) = false := by simpa using mem
        simp only [RecordCursor.advance, no, Bool.false_eq_true, ite_false]
        constructor
        · intro k hk
          by_cases eq : k = slot n
          · simp [eq]
          · simp only [eq, ite_false]
            exact seen k ((Array.mem_push.mp hk).resolve_right eq)
        · intro j hj
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
          · exact Array.mem_push.mpr (Or.inr rfl)
          · exact Array.mem_push.mpr (Or.inl (args _ lt))
  exact (walk instr.accounts.size).1 _ ((walk instr.accounts.size).2 i hi)

private structure ValidOffsets (c : RecordCursor) : Prop where
  earlier : ∀ k p, c.offset k = some p → p < c.next
  unique : ∀ i j p, c.offset i = some p → c.offset j = some p → i = j

private theorem ValidOffsets.advance {c : RecordCursor} (h : ValidOffsets c) (k n : Nat) :
    ValidOffsets (c.advance k n) := by
  unfold RecordCursor.advance
  split
  · exact ⟨fun j p has => Nat.lt_of_lt_of_le (h.earlier j p has) (Nat.le_add_right c.next 8), h.unique⟩
  · have grows : c.next < nextRecord c.next n := by unfold nextRecord; omega
    constructor
    · intro j p atSlot; change (if j = k then _ else _) = some p at atSlot
      split at atSlot
      · cases atSlot; exact grows
      · exact Nat.lt_trans (h.earlier j p atSlot) grows
    · intro i j p left right
      change (if i = k then some c.next else c.offset i) = some p at left
      change (if j = k then some c.next else c.offset j) = some p at right
      split at left <;> split at right
      · exact ‹i = k›.trans ‹j = k›.symm
      · cases left; exact (Nat.lt_irrefl _ (h.earlier j _ right)).elim
      · cases right; exact (Nat.lt_irrefl _ (h.earlier i _ left)).elim
      · exact h.unique i j p left right

/-- Equal full-record pointers denote the same physical transaction slot.
This also holds when keys or account contents in the supplied table coincide. -/
theorem recordOffsets_injective {instr : InstrInfo} {pre : Array Nat} {i j p : Nat}
    (left : recordOffsets instr pre i = some p) (right : recordOffsets instr pre j = some p) : i = j := by
  have valid (n : Nat) : ValidOffsets (RecordCursor.before instr pre n) := by
    induction n with
    | zero =>
      constructor
      · intro _ _ e; cases e
      · intro _ _ _ e; cases e
    | succ n ih => rw [RecordCursor.before_succ]; exact ih.advance _ _
  exact (valid instr.accounts.size).unique i j p left right

end Svm.AlignedInput

namespace Svm.AlignedOutput
open Deserialize AlignedInput

/-- Account values at any prefix of the loader loop, including every slot
outside the instruction. The key used to look up a slot survives the loop. -/
structure Readback (before after : TxnCtx) (out : ByteArray) (record : Nat → Option Nat) : Prop where
  keys : after.keys = before.keys
  slot : ∀ j, match record j with
    | none => after.accounts[j]? = before.accounts[j]?
    | some start => ∃ old now, before.accounts[j]? = some old ∧ after.accounts[j]? = some now ∧
        RecordResult out start old now

private def ValidCursor (c : RecordCursor) : Prop := ∀ j, c.seen.contains j = false → c.offset j = none

private theorem valid_advance {c : RecordCursor} (h : ValidCursor c) (slot len : Nat) :
    ValidCursor (c.advance slot len) := by
  intro j hj
  unfold RecordCursor.advance at hj ⊢
  split at hj
  · rename_i found
    simp only [found, ite_true]
    exact h j hj
  · rename_i fresh
    simp only [fresh, Bool.false_eq_true, ite_false]
    have missing : j ∉ c.seen.push slot := by simpa using hj
    have old : j ∉ c.seen := fun mem => missing (Array.mem_push.mpr (.inl mem))
    have ne : j ≠ slot := fun eq => missing (Array.mem_push.mpr (.inr eq))
    simpa only [ne, ite_false] using h j (by simpa using old)

private theorem fresh_slot {cfg : SerializeCfg} {instr : InstrInfo} {pre : Array Nat} {out : ByteArray}
    {i : Nat} {arg : InstrAccount} {c : RecordCursor} {t last : TxnCtx} {r : ForInStep (Nat × Array Nat)}
    (pos : instr.accounts[i]? = some arg) (fresh : c.seen.contains arg.indexInTxn = false)
    (ran : Runs (abiV1Step cfg instr pre out i (c.next, c.seen)) t r last) :
    ∃ a, t.accounts[arg.indexInTxn]? = some a := by
  cases slot : t.accounts[arg.indexInTxn]? with
  | some a => exact ⟨a, rfl⟩
  | none =>
    have bang := getBang_of_getElem? pos
    simp only [abiV1Step, getD_default, getD_zero, bang, fresh, Bool.false_eq_true, ite_false] at ran
    obtain ⟨a, mid, read, _⟩ := Wp.bind_eq_ok ran
    have fail : (acctOf instr i).run t = (.error .missingAccount, t) := by
      simp only [acctOf, run_bind, run_get, TxnCtx.instrAcct?, pos, Option.bind_some, slot, Option.map_none]
      rfl
    change (acctOf instr i).run t = _ at read
    rw [fail] at read
    cases read

private theorem position_result {cfg : SerializeCfg} (flat : cfg.vasAdjust = false)
    {initial t last : TxnCtx} {instr : InstrInfo} {pre : Array Nat} {out : ByteArray}
    {i : Nat} {c : RecordCursor} {r : ForInStep (Nat × Array Nat)}
    (valid : ValidCursor c) (prior : Readback initial t out c.offset) (hi : i < instr.accounts.size)
    (ran : Runs (abiV1Step cfg instr pre out i (c.next, c.seen)) t r last) :
    let next := c.position instr pre i
    r = .yield (next.next, next.seen) ∧ Readback initial last out next.offset := by
  let arg := instr.accounts[i]
  have pos : instr.accounts[i]? = some arg := Array.getElem?_eq_getElem hi
  have bang := getBang_of_getElem? pos
  dsimp only [RecordCursor.position]
  rw [bang]
  cases found : c.seen.contains arg.indexInTxn with
  | true =>
    have dup := duplicate (cfg := cfg) (instr := instr) pre out t (start := c.next) (i := i)
      (seen := c.seen) (by simpa only [bang] using found)
    have eq := Prod.mk.inj (dup.symm.trans ran)
    obtain rfl := eq.2
    exact ⟨by simpa only [RecordCursor.advance, found, ite_true] using (Except.ok.inj eq.1).symm,
      by simpa only [RecordCursor.advance, found, ite_true] using prior⟩
  | false =>
    obtain ⟨a, slot⟩ := fresh_slot pos found ran
    obtain ⟨result, b, write, record⟩ := fresh_result flat pos slot found ran
    simp only [RecordCursor.advance, found, Bool.false_eq_true, ite_false]
    refine ⟨result, write.keys.trans prior.keys, fun j => ?_⟩
    by_cases same : j = arg.indexInTxn
    · subst j
      have before := prior.slot arg.indexInTxn
      rw [valid _ found] at before
      simp only [ite_true, eq_self]
      exact ⟨a, b, before.symm.trans slot, write.atSlot, record⟩
    · simp only [same, ite_false]
      have was := prior.slot j
      cases h : c.offset j with
      | none => simpa only [h, write.other j same] using was
      | some start =>
        rw [h] at was
        obtain ⟨old, now, h₁, h₂, val⟩ := was
        exact ⟨old, now, h₁, (write.other j same).trans h₂, val⟩

private theorem loop_result {cfg : SerializeCfg} (flat : cfg.vasAdjust = false)
    {initial : TxnCtx} {instr : InstrInfo} {pre : Array Nat} {out : ByteArray}
    (positions : List Nat) (bounds : ∀ i ∈ positions, i < instr.accounts.size)
    (c : RecordCursor) (valid : ValidCursor c) {t last : TxnCtx}
    (prior : Readback initial t out c.offset) {r : Nat × Array Nat}
    (ran : Runs (forIn positions (c.next, c.seen) (abiV1Step cfg instr pre out)) t r last) :
    Readback initial last out (positions.foldl (RecordCursor.position instr pre) c).offset := by
  induction positions generalizing t c r with
  | nil =>
    change (.ok _, t) = (Except.ok r, last) at ran
    exact (Prod.mk.inj ran).2 ▸ prior
  | cons i rest ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨step, mid, one, tail⟩ := Wp.bind_eq_ok ran
    obtain ⟨stepEq, updated⟩ := position_result flat valid prior (bounds i (by simp)) one
    cases stepEq
    exact ih (fun j hj => bounds j (by simp [hj])) (c.position instr pre i)
      (valid_advance valid _ _) updated tail

/-- Every successful flat aligned deserialization returns the values in the
first full record at each physical transaction slot. Repeated arguments see
one result. Unreferenced accounts and the entire key table remain equal. -/
theorem deserialize_slots {cfg : SerializeCfg} (flat : cfg.vasAdjust = false)
    {t last : TxnCtx} {instr : InstrInfo} {pre : Array Nat} {out : ByteArray}
    (ran : deserializeParameters cfg t instr false pre out = (.ok (), last)) :
    Readback t last out (recordOffsets instr pre) := by
  change Runs ((forIn [0:instr.accounts.size] (8, #[]) (abiV1Step cfg instr pre out)) >>= fun _ => pure ())
    t () last at ran
  obtain ⟨r, mid, loop, done⟩ := Wp.bind_eq_ok ran
  change (.ok (), mid) = (Except.ok (), last) at done
  obtain rfl := (Prod.mk.inj done).2
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have size : ([0:instr.accounts.size] : Std.Legacy.Range).size = instr.accounts.size := by simp [Std.Legacy.Range.size]
  rw [size] at loop
  refine loop_result (t := t) (initial := t) (last := mid) (instr := instr) (pre := pre) (out := out)
    flat (List.range' 0 instr.accounts.size) ?_ ({} : RecordCursor) ?_ ?_ loop
  · intro i hi
    obtain ⟨j, bound, eq⟩ := List.mem_range'.mp hi
    omega
  · intro _ _
    rfl
  · exact ⟨rfl, fun _ => rfl⟩

end Svm.AlignedOutput
