import Svm.Exec.Specialize
import Svm.Exec.CompileForExec
import Svm.Spec.Runtime.Serialize

namespace Svm.Exec.Serialize
open Svm.Serialize (indexByte duplicateOf)

private abbrev Table := Vector (Option Nat) 256

/-- Visit positions backwards so an earlier reference overwrites every
later one for the same byte. Only the account indices are needed here. -/
private def fill (accounts : Array InstrAccount) : (n : Nat) → n ≤ accounts.size → Table → Table
  | 0, _, table => table
  | i + 1, h, table =>
    let key := indexByte accounts[i]
    fill accounts i (by omega) (table.set key.val (some i) key.isLt)

private theorem fill_get (accounts : Array InstrAccount) (n : Nat) (h : n ≤ accounts.size)
    (table : Table) (key : Fin 256) :
    (fill accounts n h table)[key.val] =
      ((accounts.toList.take n).findIdx? (fun a => indexByte a == key)).or table[key.val] := by
  induction n generalizing table with
  | zero => simp [fill]
  | succ i ih =>
    have hi : i < accounts.toList.length := by simp; omega
    rw [fill, ih, List.take_succ_eq_append_getElem hi, List.findIdx?_append, Option.or_assoc]
    simp only [Vector.getElem_set, Fin.val_inj, List.findIdx?_singleton, Array.getElem_toList]
    by_cases same : indexByte accounts[i] = key <;> simp [same, Nat.min_eq_left (show i ≤ accounts.size by omega)]

private def indexedWriter (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo) (v0 : Bool) (programKey : Pubkey) :
    Refinement (Svm.Serialize.writeParameters cfg t instr v0 programKey) :=
  let table := fill instr.accounts instr.accounts.size (Nat.le_refl _) (Vector.replicate 256 none)
  let earlier := fun (pos : Nat) (a : InstrAccount) =>
    table[(indexByte a).val].bind (Option.guard fun first => first < pos)
  have lookup : earlier = duplicateOf instr.accounts := by
    funext pos a
    simp only [earlier, table, fill_get, Vector.getElem_replicate, Option.or_none,
      List.take_of_length_le (show instr.accounts.toList.length ≤ instr.accounts.size by simp),
      duplicateOf, List.findIdx?_take]
  ⟨_, by unfold Svm.Serialize.writeParameters; rw [← lookup]⟩

def writeParameters (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo) (v0 : Bool) (programKey : Pubkey) :=
  (indexedWriter cfg t instr v0 programKey).val

@[csimp] theorem writeParameters_eq : Svm.Serialize.writeParameters = writeParameters := by
  funext cfg t instr v0 programKey
  exact (indexedWriter cfg t instr v0 programKey).property.symm

compile_for_exec Svm.Serialize.run as run
compile_for_exec Svm.serializeParameters as serializeParameters

end Svm.Exec.Serialize
