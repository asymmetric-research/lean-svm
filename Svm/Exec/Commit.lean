import Svm.Exec.Blake3
import Svm.Exec.Specialize
import Svm.Spec.Block

/-!
# Parallel account hashing at commit

`SlotBank.put` subtracts the lattice hash of an account's old state and adds
the hash of its new state. Each hash depends on one account only. For a batch
of writes to distinct keys, `putAllPar` computes every hash in parallel, then
applies the writes in their original order with the same subtractions and
additions. The resulting bank, lattice hash included, is the one sequential
`put`s produce (`putAllPar_eq`).
-/

namespace Svm.Exec
open SlotBank

/-- The state `put` stores: an account without lamports does not exist. -/
def stored (a : Account) : Option Account := if a.lamports = 0 then none else some a

/-- The lattice hash `put` subtracts for an address whose state was `old`. -/
def oldHash (old : Option Account) (key : Pubkey) : ByteArray := LtHash.ofAccount key (old.getD emptyAccount)

/-- The lattice hash `put` adds for writing `a`. -/
def newHash (key : Pubkey) (a : Account) : ByteArray := LtHash.ofAccount key ((stored a).getD emptyAccount)

/-- `SlotBank.put` with both hashes supplied. -/
def putHashed (b : SlotBank) (key : Pubkey) (a : Account) (hOld hNew : ByteArray) : SlotBank :=
  let old := b.account key
  let new := stored a
  let inputs := b.epochInputs
  let inputs := if a.owner == Pubkey.stakeProgram && (old.map (·.owner)) != some Pubkey.stakeProgram then
      {inputs with stakeKeys := inputs.stakeKeys.map fun ks => if ks.contains key then ks else ks.push key}
    else inputs
  { b with
    epochInputs := inputs
    writtenKeys := b.writtenKeys.map (key :: ·)
    account := fun k => if k = key then new else b.account k
    lthash := LtHash.add (LtHash.sub b.lthash hOld) hNew }

theorem put_eq_putHashed (b : SlotBank) (key : Pubkey) (a : Account) :
    b.put key a = putHashed b key a (oldHash (b.account key) key) (newHash key a) := rfl

theorem put_account (b : SlotBank) (key k : Pubkey) (a : Account) :
    (b.put key a).account k = if k = key then stored a else b.account k := rfl

/-- Writes, applied in order. -/
def putAll (b : SlotBank) (ws : List (Pubkey × Account)) : SlotBank :=
  ws.foldl (fun b w => b.put w.1 w.2) b

/-- Writes with their hashes, applied in order. -/
def putAllHashed (b : SlotBank) : List ((Pubkey × Account) × ByteArray × ByteArray) → SlotBank
  | [] => b
  | (w, h) :: rest => putAllHashed (putHashed b w.1 w.2 h.1 h.2) rest

/-- `putAll`, with the hashes of every write computed in parallel when the
keys are distinct. A task receives one address and one account. -/
def putAllPar (b : SlotBank) (ws : List (Pubkey × Account)) : SlotBank :=
  if (ws.map (·.1)).Nodup then
    let jobs := ws.map fun w => (b.account w.1, w)
    let hashes := parMap2 (fun j => oldHash j.1 j.2.1) (fun j => newHash j.2.1 j.2.2) jobs
    putAllHashed b (ws.zip hashes)
  else putAll b ws

/-- Hashes taken from `b` are still right for a bank `c` that agrees with `b`
at every key still to be written. -/
private theorem putAllHashed_eq (b : SlotBank) :
    ∀ (ws : List (Pubkey × Account)) (c : SlotBank), (ws.map (·.1)).Nodup →
      (∀ w ∈ ws, c.account w.1 = b.account w.1) →
      putAllHashed c (ws.zip (ws.map fun w => (oldHash (b.account w.1) w.1, newHash w.1 w.2))) = putAll c ws
  | [], _, _, _ => rfl
  | w :: rest, c, hnd, hc => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.map_cons, List.zip_cons_cons, putAllHashed, putAll, List.foldl_cons]
    rw [← hc w List.mem_cons_self, ← put_eq_putHashed]
    refine putAllHashed_eq b rest (c.put w.1 w.2) hnd.2 fun w' hw' => ?_
    have hne : w'.1 ≠ w.1 := fun h => hnd.1 ⟨w', hw', h⟩
    simp [put_account, hne, hc w' (List.mem_cons_of_mem _ hw')]

theorem putAllPar_eq (b : SlotBank) (ws : List (Pubkey × Account)) : putAllPar b ws = putAll b ws := by
  unfold putAllPar
  split
  · rename_i hnd
    simp only [parMap2_eq, List.map_map]
    exact putAllHashed_eq b ws b hnd fun _ _ => rfl
  · rfl

/-- What `commitStep` stores for account `i`, if anything. -/
def writeAt (o : TxnOutcome) (i : Nat) : Option (Pubkey × Account) :=
  match o.keys[i]?, o.after[i]?, o.writable[i]? with
  | some k, some a, some true => some (k, a)
  | _, _, _ => none

/-- The writes of a successful transaction: its writable accounts, in order. -/
def writes (o : TxnOutcome) : List (Pubkey × Account) := (List.range o.keys.size).filterMap (writeAt o)

private theorem commitStep_eq (o : TxnOutcome) (b : SlotBank) (i : Nat) :
    commitStep o b i = match writeAt o i with | some w => b.put w.1 w.2 | none => b := by
  unfold commitStep writeAt
  generalize o.keys[i]? = k
  generalize o.after[i]? = a
  generalize o.writable[i]? = w
  rcases k with _ | k <;> rcases a with _ | a <;> rcases w with _ | _ | _ <;> rfl

private theorem foldl_filterMap {f : α → Option β} {g : γ → β → γ} :
    ∀ (l : List α) (c : γ),
      (l.filterMap f).foldl g c = l.foldl (fun c x => match f x with | some y => g c y | none => c) c
  | [], _ => rfl
  | x :: l, c => by cases h : f x <;> simp [h, foldl_filterMap l]

theorem foldl_commitStep (o : TxnOutcome) (b : SlotBank) :
    (List.range o.keys.size).foldl (commitStep o) b = putAllPar b (writes o) := by
  rw [putAllPar_eq, putAll, writes, foldl_filterMap]
  congr 1
  funext c i
  rw [commitStep_eq]
  cases writeAt o i <;> rfl

private def commitAccountsRef : Refinement @SlotBank.commitAccounts :=
  ⟨_, by delta SlotBank.commitAccounts; simp only [foldl_commitStep]; rfl⟩

def commitAccounts := commitAccountsRef.val
@[csimp] theorem commitAccounts_eq : @SlotBank.commitAccounts = @commitAccounts := commitAccountsRef.property.symm

-- Recompile the caller with the replacement registered.
compile_for_exec SlotBank.commit as commit

end Svm.Exec
