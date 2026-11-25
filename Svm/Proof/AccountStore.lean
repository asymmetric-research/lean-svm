import Svm.Spec.SlotBank

namespace Svm.AccountStore

theorem lookup_erase (s : AccountStore) (k q : Pubkey) :
    (s.erase k).lookup q = if q = k then none else s.lookup q := s.lookup_set k q none

private theorem nodup_entries (s : AccountStore) : s.entries.Nodup :=
  List.Pairwise.of_map Prod.fst (fun _ _ h eq => h (congrArg Prod.fst eq))
    (s.keys_entries ▸ s.nodup_keys)

/-- Isolate one address in any order-independent fold of the account set. -/
theorem entries_split (s : AccountStore) (k : Pubkey) :
    s.entries.Perm (((s.lookup k).toList.map (k, ·)) ++ (s.erase k).entries) := by
  cases h : s.lookup k with
  | none =>
    have eq : s.erase k = s := by
      ext q; by_cases same : q = k <;> simp [lookup_erase, same, h]
    simp [eq]
  | some a =>
    simp only [Option.toList_some, List.map_singleton, List.singleton_append]
    apply (List.perm_ext_iff_of_nodup s.nodup_entries (List.nodup_cons.mpr ⟨?_, (s.erase k).nodup_entries⟩)).mpr
    · rintro ⟨q, v⟩
      by_cases same : q = k
      · simp [mem_entries, lookup_erase, same, h, eq_comm]
      · simp [mem_entries, lookup_erase, same]
    · simp [mem_entries, lookup_erase]

/-- A write replaces just one contribution to a natural-valued whole-bank
sum. Deleting an absent address and overwriting a live one obey the same law. -/
def total (s : AccountStore) (f : Pubkey → Account → Nat) : Nat :=
  (s.entries.map (fun (k, a) => f k a)).sum

private theorem total_split (s : AccountStore) (f : Pubkey → Account → Nat) (k : Pubkey) :
    s.total f = ((s.lookup k).map (f k)).getD 0 + (s.erase k).total f := by
  have h := ((s.entries_split k).map (fun (p : Pubkey × Account) => f p.1 p.2)).sum_nat
  cases found : s.lookup k <;> simpa [total, found] using h

theorem total_put (s : AccountStore) (f : Pubkey → Account → Nat) (k : Pubkey) (a : Account) :
    (s.put k a).total f + ((s.lookup k).map (f k)).getD 0 =
      s.total f + (a.stored?.map (f k)).getD 0 := by
  have frame : (s.put k a).erase k = s.erase k := by
    ext q; by_cases same : q = k <;> simp [lookup_erase, lookup_put, same]
  rw [total_split (s.put k a) f k, total_split s f k, frame, lookup_put]
  simp only [ite_true]; omega

end Svm.AccountStore

namespace Svm.SlotBank

theorem accounts_put (b : SlotBank) (k : Pubkey) (a : Account) :
    (b.put k a).accounts = b.accounts.put k a := by
  ext q; simp [account_put, AccountStore.lookup_put]

/-- Whole-bank predicates for a complete snapshot. During transaction
processing the bank holds collected fees outside the live accounts. -/
def capitalizationAccounted (b : SlotBank) : Prop :=
  b.capitalization = b.accounts.total (fun _ a => a.lamports) + b.executionFees + b.priorityFees

def latticeAccounted (b : SlotBank) : Prop :=
  b.lthash = b.accounts.entries.foldl (fun h (k, a) => LtHash.add h (LtHash.ofAccount k a)) LtHash.zero

/-- A tracked runtime write preserves whole-bank capitalization when the
result fits the bank's u64 counter. This includes creation and deletion. -/
theorem capitalizationAccounted_putTracked {b : SlotBank} (h : b.capitalizationAccounted) (k : Pubkey) (a : Account)
    (fits : b.capitalization + a.lamports - (b.get k).lamports < 2^64) :
    (b.putTracked k a).capitalizationAccounted := by
  let value := fun (_ : Pubkey) (v : Account) => v.lamports
  have delta := b.accounts.total_put value k a
  have old : ((b.accounts.lookup k).map (value k)).getD 0 = (b.get k).lamports := by
    rw [lookup_accounts, get]; cases b.account k <;> rfl
  have newVal : (a.stored?.map (value k)).getD 0 = a.lamports := by
    by_cases zero : a.lamports = 0 <;> simp [Account.stored?, value, zero]
  rw [old, newVal] at delta
  change b.capitalization = b.accounts.total value + b.executionFees + b.priorityFees at h
  have ac : (b.putTracked k a).accounts = (b.put k a).accounts := by unfold accounts; rfl
  unfold capitalizationAccounted
  rw [ac, accounts_put]
  dsimp only [putTracked]
  have cap : (b.put k a).capitalization = b.capitalization := rfl
  have fees : (b.put k a).executionFees = b.executionFees := rfl
  have prio : (b.put k a).priorityFees = b.priorityFees := rfl
  rw [cap, fees, prio]
  have bound : (b.get k).lamports ≤ b.capitalization + a.lamports := by omega
  rw [Nat.sub_add_comm bound, Nat.add_mod_right, Nat.mod_eq_of_lt fits]
  dsimp only [value] at delta h
  omega

end Svm.SlotBank
