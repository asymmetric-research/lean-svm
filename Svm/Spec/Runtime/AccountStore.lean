import Svm.Spec.Runtime.Context
import Std.Data.ExtTreeMap

namespace Svm

abbrev AddressMap (α : Type) := Std.ExtTreeMap Pubkey α
abbrev LiveAccount := { a : Account // a.lamports ≠ 0 }

def Account.live? (a : Account) : Option LiveAccount :=
  if h : a.lamports = 0 then none else some ⟨a, h⟩

def Account.stored? (a : Account) : Option Account := if a.lamports = 0 then none else some a

@[simp] theorem Account.map_live? (a : Account) : a.live?.map Subtype.val = a.stored? := by
  unfold live? stored?; split <;> rfl

/-- The complete finite set of live accounts in a modelled bank. Order is
lexicographic by address and does not depend on the history of writes. -/
structure AccountStore where
  live : AddressMap LiveAccount := ∅

namespace AccountStore

def lookup (s : AccountStore) (k : Pubkey) : Option Account := s.live[k]?.map Subtype.val
def keys (s : AccountStore) := s.live.keys
def entries (s : AccountStore) : List (Pubkey × Account) :=
  s.live.toList.map fun (k, a) => (k, a.val)

def erase (s : AccountStore) (k : Pubkey) : AccountStore := ⟨s.live.erase k⟩
def set (s : AccountStore) (k : Pubkey) : Option LiveAccount → AccountStore
  | none => s.erase k
  | some a => ⟨s.live.insert k a⟩
def put (s : AccountStore) (k : Pubkey) (a : Account) := s.set k a.live?

@[ext] theorem ext {s t : AccountStore} (h : ∀ k, s.lookup k = t.lookup k) : s = t := by
  suffices s.live = t.live by cases s; cases t; congr
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  specialize h k
  unfold lookup at h
  cases hs : s.live[k]? <;> cases ht : t.live[k]? <;> simp_all [Subtype.ext_iff]

theorem mem_keys (s : AccountStore) (k : Pubkey) : k ∈ s.keys ↔ (s.lookup k).isSome := by
  rw [keys, Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_isSome_getElem?]
  simp [lookup]

theorem nodup_keys (s : AccountStore) : s.keys.Nodup := s.live.nodup_keys

theorem keys_entries (s : AccountStore) : s.entries.map Prod.fst = s.keys := by
  simp [entries, keys, List.map_map, Function.comp_def]

theorem mem_entries (s : AccountStore) (k : Pubkey) (a : Account) :
    (k, a) ∈ s.entries ↔ s.lookup k = some a := by
  cases h : s.live[k]? <;>
    simp [entries, lookup, List.mem_map, Prod.exists, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, h,
      Subtype.ext_iff]
  rintro rfl
  exact ‹LiveAccount›.property

theorem lookup_set (s : AccountStore) (k q : Pubkey) (v : Option LiveAccount) :
    (s.set k v).lookup q = if q = k then v.map Subtype.val else s.lookup q := by
  by_cases h : q = k
  · subst q; cases v <;> simp [set, erase, lookup]
  · cases v <;> simp [set, erase, lookup, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq, h, Ne.symm h]

theorem lookup_put (s : AccountStore) (k q : Pubkey) (a : Account) :
    (s.put k a).lookup q = if q = k then a.stored? else s.lookup q := by
  simp only [put, lookup_set, Account.map_live?]

end AccountStore

/-- A slot's actual changes. No binding means untouched; a binding to
`none` is an explicit deletion, even if the parent had no such account. -/
abbrev AccountDelta := AddressMap (Option LiveAccount)

namespace AccountDelta

def lookup (d : AccountDelta) (parent : AccountStore) (k : Pubkey) : Option Account :=
  match d[k]? with
  | none => parent.lookup k
  | some v => v.map Subtype.val

def applyTo (d : AccountDelta) (parent : AccountStore) : AccountStore :=
  d.foldl (fun s k v => s.set k v) parent

theorem lookup_applyTo (d : AccountDelta) (parent : AccountStore) (k : Pubkey) :
    (applyTo d parent).lookup k = lookup d parent k := by
  rw [applyTo, Std.ExtTreeMap.foldl_eq_foldl_toList]
  have fold (xs : List (Pubkey × Option LiveAccount)) (s : AccountStore)
      (consistent : ∀ p ∈ xs, d[p.1]? = some p.2) :
      (xs.foldl (fun (s : AccountStore) p => s.set p.1 p.2) s).lookup k =
        if k ∈ xs.map Prod.fst then lookup d parent k else s.lookup k := by
    induction xs generalizing s with
    | nil => simp
    | cons p xs ih =>
      rw [List.foldl_cons, ih _ (fun q h => consistent q (List.mem_cons_of_mem _ h)), AccountStore.lookup_set]
      by_cases mem : k ∈ xs.map Prod.fst <;> by_cases same : k = p.1 <;>
        simp [mem, same, lookup, consistent p List.mem_cons_self] at *
  rw [fold _ parent (fun (k, v) => Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp),
    Std.ExtTreeMap.map_fst_toList_eq_keys]
  simp only [Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_isSome_getElem?]
  cases h : d[k]? <;> simp [lookup, h]

end AccountDelta

/-- Key in a bank's status cache: the recent blockhash a transaction names and
its message hash. -/
structure ProcessedKey where
  blockhash : ByteArray
  messageHash : ByteArray
  deriving DecidableEq

namespace ProcessedKey

instance : Ord ProcessedKey := ⟨compareLex (compareOn blockhash) (compareOn messageHash)⟩
instance : Std.TransOrd ProcessedKey :=
  inferInstanceAs (Std.TransCmp (compareLex (compareOn blockhash) (compareOn messageHash)))

instance : Std.LawfulEqOrd ProcessedKey where
  eq_of_compare := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [compare, compareLex, compareOn, Ordering.then_eq_eq] at h
    obtain rfl : a1 = b1 := Std.LawfulEqOrd.compare_eq_iff_eq.mp h.1
    obtain rfl : a2 = b2 := Std.LawfulEqOrd.compare_eq_iff_eq.mp h.2
    rfl

end ProcessedKey

/-- Extensional status cache of processed `(recentBlockhash, messageHash)` pairs. -/
abbrev ProcessedSet := Std.ExtTreeMap ProcessedKey Unit

end Svm
