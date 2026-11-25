import Svm.Proof.Exec.Serialize
import Svm.Spec.Runtime.AccountRegions

namespace Svm

/-- Every writable account-data region has a writable borrow owned by the
program. Writable ABI metadata regions do not map an account. The test uses
the live VM permission bit, not the bit saved at serialization time. -/
def RegionsValid (ds : Array RegionDesc) (instr : InstrInfo) (t : TxnCtx) (rs : Array InputRegion) : Prop :=
  ∀ (j : Nat) d r i, ds[j]? = some d → rs[j]? = some r → d.account = some i →
    r.writable = true → t.canDataBeChanged instr i = .ok ()

namespace Serialize

private def Permissions (t : TxnCtx) (instr : InstrInfo) (ds : Array RegionDesc) : Prop :=
  ∀ d ∈ ds, ∀ i, d.account = some i → d.writable = (t.canDataBeChanged instr i).isOk

private theorem permissions_push_none (s : St) (off sz cap : Nat) (w direct : Bool)
    (h : Permissions t instr s.regions) :
    Permissions t instr (s.pushRegion off sz cap w none direct).regions := by
  intro d hd i hi
  rcases Array.mem_push.mp hd with old | rfl
  · exact h d old i hi
  · cases hi

private theorem permissions_write (cfg : SerializeCfg) (s : St) (i : Nat) (data : ByteArray) (v0 : Bool)
    (h : Permissions t instr s.regions) :
    Permissions t instr (writeAccount cfg s i data v0 (t.canDataBeChanged instr i).isOk).1.regions := by
  intro d hd j hj
  unfold writeAccount at hd
  repeat' split at hd
  all_goals simp only [St.push, St.pushRegion] at hd
  all_goals grind [Permissions]

private theorem run_permissions (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo) (v0 : Bool) :
    Post (fun sr => Permissions t instr sr.regions) (run cfg t instr v0) := by
  unfold run writeParameters
  dsimp only
  split
  · exact Post.throw _
  split
  · refine Post.bind (fun b => Permissions t instr b.1.regions) ?_ ?_
    · apply Post.forIn_range
      · intro i b hb
        repeat' split
        all_goals first
          | exact Post.throw _
          | (apply Post.pure
             simp only [Post.stepVal, push_regions]
             first | exact hb | exact permissions_write _ _ _ _ _ hb)
      · simp [Permissions, St.push]
    · intro b hb
      split
      · refine Post.bind (fun s => Permissions t instr s.regions) ?_ ?_
        · apply Post.forIn_range
          · intro i s hs; exact Post.pure hs
          · exact hb
        · intro s hs; exact Post.pure (permissions_push_none _ _ _ _ _ _ hs)
      · exact Post.pure (permissions_push_none _ _ _ _ _ _ hb)
  · exact Post.throw _

end Serialize

/-- Both loader ABIs, including segmented and directly mapped data. -/
theorem serialize_regionsValid {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo} {v0 : Bool} {sr : Serialized}
    (h : serializeParameters cfg t instr v0 = .ok sr) : RegionsValid sr.regions instr t (sr.inputRegions t instr) := by
  intro j d r i hd hr hi hw
  simp only [Serialized.inputRegions, Array.getElem?_map, hd, Option.map_some, Option.some.injEq] at hr
  subst r
  have eq := (Serialize.run_permissions cfg t instr v0).out sr h d (Array.mem_of_getElem? hd) i hi
  cases hp : t.canDataBeChanged instr i <;> simp_all [Except.isOk, Except.toBool]

/-- Returning to the VM after CPI cannot leave a stale writable mapping,
including when the callee changes the owner or the invocation fails. -/
theorem pushAccounts_regionsValid (ds : Array RegionDesc) (instr : InstrInfo) (t : TxnCtx) (mem : Memory) :
    RegionsValid ds instr t (pushAccounts ds instr t mem).input := by
  intro j d r i hd hr hi hw
  simp only [pushAccounts, Array.getElem?_mapIdx] at hr
  simp [hd, hi] at hr
  obtain ⟨_, _, rfl⟩ := hr
  cases hp : t.canDataBeChanged instr i <;> simp_all [Except.isOk, Except.toBool]

/-- Only the region permissions, indexed exactly as in `Memory.translate`. -/
def Memory.writePermissions (m : Memory) := m.input.map InputRegion.writable

theorem RegionsValid.of_permissions {ds ix t} {a b : Memory} (h : RegionsValid ds ix t a.input)
    (eq : b.writePermissions = a.writePermissions) : RegionsValid ds ix t b.input := by
  intro j d r i hd hr hi hw
  have slot := congrArg (fun (rs : Array Bool) => rs[j]?) eq
  simp only [Memory.writePermissions, Array.getElem?_map, hr, Option.map_some, hw] at slot
  obtain ⟨r', hr', w⟩ := Option.map_eq_some_iff.mp slot.symm
  exact h j d r' i hd hr' hi w

namespace Memory

@[simp] theorem setBytes_permissions (m : Memory) (loc : RegionId) (b : ByteArray) :
    (m.setBytes loc b).writePermissions = m.writePermissions := by
  cases loc <;> try rfl
  apply Array.ext_getElem?
  intro j
  simp only [writePermissions, setBytes, Array.getElem?_map, Array.getElem?_modify]
  split <;> simp [Option.map_map, Function.comp_def]

@[simp] theorem store_permissions (m : Memory) (l : Loc) (n : Nat) (v : U64) :
    (m.store l n v).writePermissions = m.writePermissions := setBytes_permissions ..

@[simp] theorem growForWrite_permissions (cfg : MemCfg) (m : Memory) (addr : U64) (sz : Nat) :
    (m.growForWrite cfg addr sz).writePermissions = m.writePermissions := by
  unfold growForWrite
  repeat' first | split | dsimp only
  all_goals first | rfl | skip
  apply Array.ext_getElem?
  intro j
  simp only [writePermissions, Array.getElem?_map, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  split <;> simp_all
  exact (Array.getElem?_eq_some_iff.mp ‹m.input[j]? = some _›).choose

/-- Even if the subsequent translation faults, growing an account's region
already requires authority. Other slots retain their original regions. -/
theorem grow_account_authorized {ds : Array RegionDesc} {instr t cfg} {m : Memory} {addr} {n idx : Nat}
    {d : RegionDesc} {i} (valid : RegionsValid ds instr t m.input) (desc : ds[idx]? = some d)
    (account : d.account = some i) (changed : (m.growForWrite cfg addr n).input[idx]? ≠ m.input[idx]?) :
    t.canDataBeChanged instr i = .ok () := by
  unfold growForWrite at changed
  repeat' first | split at changed | dsimp only at changed
  all_goals try exact (changed rfl).elim
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at changed
  split at changed
  · subst idx
    apply valid _ _ _ _ desc (by assumption) account
    simp_all
  · exact (changed rfl).elim

/-- A store translation into mapped account data requires the current
borrow, regardless of payload or reserved capacity. -/
theorem translate_account_write {ds : Array RegionDesc} {instr t cfg} {m : Memory} {addr n idx off} {d : RegionDesc} {i}
    (valid : RegionsValid ds instr t m.input) (desc : ds[idx]? = some d) (account : d.account = some i)
    (ok : m.translate cfg addr n true = some ⟨.input idx, off⟩) : t.canDataBeChanged instr i = .ok () := by
  unfold translate at ok
  dsimp only at ok
  repeat' first | split at ok | dsimp only at ok
  all_goals first
    | contradiction
    | (simp at ok; done)
    | (cases ok; apply valid _ _ _ _ desc (by assumption) account; simp_all)

end Memory
end Svm
