import Svm.Exec.Par
import Svm.Exec.CompileForExec
import Svm.Spec.Hash.LtHash

/-!
# Parallel BLAKE3 subtrees

BLAKE3 combines the chaining values of the two halves of its input in a
binary tree. The halves are independent, so for a large subtree the left half
is hashed on another thread while this one hashes the right. The output is
`Crypto.Blake3.subtree`'s (`subtreePar_eq`).
-/

namespace Svm.Exec.Blake3
open Crypto.Blake3

/-- Subtrees of at least this many bytes hash their left half in parallel. -/
def parallelMin : Nat := 64 * chunkLen

def subtreePar : Nat → ByteArray → Nat → Nat → Nat → Output
  | 0, b, off, len, counter => chunkOutput b off (min len chunkLen) counter
  | fuel + 1, b, off, len, counter =>
    if len ≤ chunkLen then chunkOutput b off len counter
    else
      let l := leftLen len
      let left := spawnIf (parallelMin ≤ len) fun _ => (subtreePar fuel b off l counter).chainingValue
      let right := (subtreePar fuel b (off + l) (len - l) (counter + l / chunkLen)).chainingValue
      { cv := iv, block := left.get ++ right, counter := 0, len := UInt32.ofNat blockLen
        flags := flagParent }

theorem subtreePar_eq : subtreePar = subtree := by
  funext fuel
  induction fuel with
  | zero => rfl
  | succ n ih => funext b off len counter; simp only [subtreePar, subtree, spawnIf_get, ih]

@[csimp] theorem subtree_eq : @subtree = @subtreePar := subtreePar_eq.symm

-- Recompile the callers with the replacement registered.
compile_for_exec Crypto.Blake3.hashXof as hashXof
compile_for_exec LtHash.ofAccount as ofAccount

end Svm.Exec.Blake3
