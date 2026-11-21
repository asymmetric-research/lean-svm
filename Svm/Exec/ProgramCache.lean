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
private theorem feature_mem (f : Feature) : f ∈ Feature.all := by
  have h : Feature.all[f.ctorIdx]? = some f := by cases f <;> rfl
  exact Array.mem_of_getElem? h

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
  have hm := List.find?_some he
  change (e.source.owner == a.owner && decide (e.source.data = a.data)) = true at hm
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  obtain rfl := sameFeatures_eq hf
  rw [e.correct]
  simp only [readyProgram, loadProgram, hm.1, hm.2]

end Svm.Exec
