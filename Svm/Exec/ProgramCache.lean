import Std.Data.HashMap
import Svm.Exec.Vm
import Svm.Exec.Loader

namespace Svm.Exec

structure Image where
  ready : ReadyProgram
  decoded : Decoded ready.program

def prepareImage (f : FeatureSet) (a : Account) : Option Image :=
  (readyProgram f a).map fun rp => ⟨rp, .prepare rp.program⟩

theorem prepareImage_eq (f : FeatureSet) (a : Account) :
    (prepareImage f a).map Image.ready = readyProgram f a := by
  simp [prepareImage, Function.comp_def]

/-- A collision can only add a bucket lookup. Every entry carries its own
certificate, including for a cached `none`; the bucket map needs no invariant. -/
structure Entry (f : FeatureSet) where
  source : Account
  image : Thunk (Option Image)
  correct : image.get.map Image.ready = readyProgram f source

private def fingerprint (d : ByteArray) : UInt64 :=
  let n := d.size
  if n < 64 then n.toUInt64 else
    [n / 2, n / 3, n / 5, n - 1, n - 9, 60, n / 7].foldl
      (fun h i => h * 1099511628211 + (d.get! i).toUInt64) n.toUInt64

structure ProgramCache where
  features : FeatureSet
  buckets : Std.HashMap UInt64 (List (Entry features)) := {}

private def Entry.fresh (f : FeatureSet) (a : Account) : Entry f :=
  ⟨a, Thunk.mk fun _ => prepareImage f a, prepareImage_eq f a⟩

def ProgramCache.build (f : FeatureSet) (accounts : Array Account) : ProgramCache :=
  ⟨f, accounts.foldl (init := {}) fun t a =>
    if bpfLoaders.contains a.owner && a.data.size ≥ 64 then
      let k := fingerprint a.data
      t.insert k (.fresh f a :: t.getD k [])
    else t⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem feature_at (f : Feature) : Feature.all[f.ctorIdx]? = some f := by cases f <;> rfl

private theorem feature_mem (f : Feature) : f ∈ Feature.all := Array.mem_of_getElem? (feature_at f)

/-- Feature environments are usually shared. The fallback compares the
actual functions extensionally, so carrying a cache across slots is sound. -/
private def sameFeatures (a b : FeatureSet) : Bool :=
  withPtrEq a b (fun _ => Feature.all.all fun f =>
    a.active f == b.active f && a.activationSlot f == b.activationSlot f) (by rintro rfl; simp)

private theorem sameFeatures_eq {a b : FeatureSet} (h : sameFeatures a b = true) : a = b := by
  change Feature.all.all _ = true at h
  have fields (f : Feature) := Array.all_eq_true'.mp h f (feature_mem f)
  simp only [Bool.and_eq_true, beq_iff_eq] at fields
  cases a; cases b
  rw [FeatureSet.mk.injEq]
  exact ⟨funext fun f => (fields f).1, funext fun f => (fields f).2⟩

/-- Select once, after epoch processing. Only equal feature environments may
share images (including negative entries). Otherwise keep just the candidate
sources and create unforced entries certified for the executing bank. -/
def ProgramCache.forFeatures (c : ProgramCache) (f : FeatureSet) : ProgramCache :=
  ⟨f, if h : sameFeatures c.features f then (sameFeatures_eq h) ▸ c.buckets
      else c.buckets.map fun _ es => es.map fun e => Entry.fresh f e.source⟩

private def sameSource (a b : Account) :=
  a.owner == b.owner && withPtrEq a.data b.data (fun _ => decide (a.data = b.data)) (by simp)

private theorem sameSource_ready (f : FeatureSet) {a b : Account} (h : sameSource a b = true) :
    readyProgram f a = readyProgram f b := by
  change (a.owner == b.owner && decide (a.data = b.data)) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [readyProgram, loadProgram, h.1, h.2]

def ProgramCache.lookup (c : ProgramCache) (f : FeatureSet) (a : Account) : Option Image :=
  if sameFeatures c.features f then
    match (c.buckets.getD (fingerprint a.data) []).find? (fun e => sameSource e.source a) with
    | some e => e.image.get
    | none => prepareImage f a
  else prepareImage f a

theorem ProgramCache.lookup_eq (c : ProgramCache) (f : FeatureSet) (a : Account) :
    (c.lookup f a).map Image.ready = readyProgram f a := by
  unfold lookup
  split <;> try exact prepareImage_eq _ _
  rename_i hf
  split <;> try exact prepareImage_eq _ _
  rename_i e he
  obtain rfl := sameFeatures_eq hf
  have hm := List.find?_some he
  exact e.correct.trans (sameSource_ready _ hm)

/-! ## Between slots

The slot-local cache is unrestricted. Only a bounded selection of this slot's
entries can outlive it. A history contains neither a bank nor a previous cache. -/

def ProgramHistory.maxEntries := 256
def ProgramHistory.maxSourceBytes := 32 * 1024 * 1024

def ProgramHistory.sourceBytes {f} (es : List (Entry f)) := (es.map (·.source.data.size)).sum

structure ProgramHistory where
  features : FeatureSet
  entries : List (Entry features)
  count_le : entries.length ≤ ProgramHistory.maxEntries
  bytes_le : ProgramHistory.sourceBytes entries ≤ ProgramHistory.maxSourceBytes

namespace ProgramHistory

/-- Detach the feature functions from the input bank/dump before closing a
long-lived thunk over them. Both fields are part of the cache identity. -/
private def snapshot (f : FeatureSet) : FeatureSet :=
  let tbl := Feature.all.map fun g => (f.active g, f.activationSlot g)
  { active := fun g => (tbl[g.ctorIdx]?.getD (false, 0)).1
    activationSlot := fun g => (tbl[g.ctorIdx]?.getD (false, 0)).2 }

private theorem snapshot_eq (f : FeatureSet) : snapshot f = f := by
  cases f
  simp only [snapshot, FeatureSet.mk.injEq]
  constructor <;> funext g <;> simp [Array.getElem?_map, feature_at]

/-- Skip entries that do not fit, without forcing either the image or the
decoded instruction table. These limits count source bytes, not heap bytes. -/
private def fit {f} (n bytes : Nat) : List (Entry f) → List (Entry f)
  | [] => []
  | e :: es =>
    match n with
    | 0 => []
    | k+1 => if e.source.data.size ≤ bytes then e :: fit k (bytes-e.source.data.size) es
             else fit (k+1) bytes es

private theorem fit_bounds {f} (es : List (Entry f)) (n bytes : Nat) :
    (fit n bytes es).length ≤ n ∧ sourceBytes (fit n bytes es) ≤ bytes := by
  induction es generalizing n bytes with
  | nil => simp [fit, sourceBytes]
  | cons e es ih =>
    cases n with
    | zero => simp [fit, sourceBytes]
    | succ k =>
      simp only [fit]
      split
      · have h := ih k (bytes-e.source.data.size)
        simp only [List.length_cons, sourceBytes, List.map_cons, List.sum_cons] at *
        omega
      · exact ih ..

private abbrev Buckets (f : FeatureSet) := Std.HashMap UInt64 (List (Entry f))

private def previous (old : Option ProgramHistory) (f : FeatureSet) : Buckets f :=
  match old with
  | none => {}
  | some h =>
    if eq : sameFeatures h.features f then
      let es : List (Entry f) := (sameFeatures_eq eq) ▸ h.entries
      es.foldl (init := {}) fun buckets e =>
        let k := fingerprint e.source.data
        buckets.insert k (e :: buckets.getD k [])
    else {}

/-- Borrow the thunk itself, not a thunk referencing an older cache. The
certificate covers negative entries too. Fingerprints only select a bucket. -/
private def borrow {f} (es : List (Entry f)) (a : Account) : Entry f :=
  match he : es.find? (fun e => sameSource e.source a) with
  | none => .fresh f a
  | some e => ⟨a, e.image, by
      have hm := List.find?_some he
      exact e.correct.trans (sameSource_ready _ hm)⟩

/-- Build the working cache *after* bank preparation. The returned history
shares its thunks with that working cache, including ones forced during CPI.
Missing, evicted and changed candidates use ordinary slot-local preparation. -/
def select (old : Option ProgramHistory) (seed : ProgramCache) (f : FeatureSet) :
    ProgramCache × ProgramHistory :=
  let g := snapshot f
  let prev := previous old g
  let buckets : Buckets g := seed.buckets.map fun k es =>
    let candidates := prev.getD k []
    es.map fun e => borrow candidates e.source
  let all := buckets.toList.flatMap Prod.snd
  let hs := fit_bounds all maxEntries maxSourceBytes
  (⟨f, (snapshot_eq f) ▸ buckets⟩,
   ⟨g, fit maxEntries maxSourceBytes all, hs.1, hs.2⟩)

theorem select_lookup_eq (old seed prepared executing a) :
    (((select old seed prepared).1.lookup executing a).map Image.ready) = readyProgram executing a :=
  ProgramCache.lookup_eq ..

/-- A change in either feature field discards the entire previous generation. -/
theorem select_features_ne (old : ProgramHistory) (seed : ProgramCache) (f : FeatureSet)
    (h : old.features ≠ f) : select (some old) seed f = select none seed f := by
  have ne : ¬ sameFeatures old.features (snapshot f) = true :=
    fun e => h ((sameFeatures_eq e).trans (snapshot_eq f))
  simp only [select, previous, dite_eq_right ne]

end ProgramHistory
end Svm.Exec
