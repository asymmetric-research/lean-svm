import Svm.Exec.CompileForExec
import Svm.Spec.Block

namespace Svm.Exec.Schedule
open Crypto.ChaCha20

/-- A stream cursor need only generate one ChaCha block per eight draws. -/
private structure Buffer (r : Rng) where
  words : Thunk (Array UInt32)
  correct : words.get = block r.key (r.pos / 8)

private def fresh (r : Rng) : Buffer r := ⟨Thunk.mk fun _ => block r.key (r.pos / 8), rfl⟩

private structure Cursor where
  rng : Rng
  buffer : Buffer rng

private def next (c : Cursor) : Nat × Cursor :=
  let r := c.rng
  let r' := { r with pos := r.pos + 1 }
  let b : Buffer r' := if h : r'.pos / 8 = r.pos / 8 then
      ⟨c.buffer.words, by rw [c.buffer.correct, h]⟩
    else fresh r'
  let j := 2 * (r.pos % 8)
  ((c.buffer.words.get[j]!).toNat + 2 ^ 32 * (c.buffer.words.get[j+1]!).toNat, ⟨r', b⟩)

private theorem next_eq (c : Cursor) : ((next c).1, (next c).2.rng) = c.rng.next := by
  simp only [next, Rng.next, c.buffer.correct]

private def roll (c : Cursor) (n : Nat) : Nat → Option (Nat × Cursor)
  | 0 => none
  | fuel + 1 =>
    let (v, c') := next c
    if v * n % 2^64 ≤ 2^64 - 1 - (2^64 - n) % n then some (v * n / 2^64, c')
    else roll c' n fuel

private theorem roll_eq (c : Cursor) (n fuel : Nat) :
    (roll c n fuel).map (fun (v, c') => (v, c'.rng)) = c.rng.roll n fuel := by
  induction fuel generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [roll, Rng.roll, ← next_eq c]
    split <;> first | rfl | apply ih

private def draws (st : Array VoteStake) (total : Nat) : Nat → Cursor → Array VoteStake → Option (Array VoteStake)
  | 0, _, acc => some acc
  | n + 1, c, acc => do
    let (x, c) ← roll c total 256
    let s ← Leaders.pick st x
    draws st total n c (acc.push s)

private theorem draws_eq (st : Array VoteStake) (total n : Nat) (c : Cursor) (acc : Array VoteStake) :
    draws st total n c acc = Leaders.drawMany st total n c.rng acc := by
  induction n generalizing c acc with
  | zero => rfl
  | succ n ih =>
    simp only [draws, Leaders.drawMany, ← roll_eq c]
    cases roll c total 256 with
    | none => rfl
    | some p =>
      obtain ⟨x, c'⟩ := p
      simp only [Option.map_some, bind, Option.bind]
      cases Leaders.pick st x <;> first | rfl | apply ih

def drawMany (st : Array VoteStake) (total n : Nat) (r : Rng) := draws st total n ⟨r, fresh r⟩

@[csimp] theorem drawMany_eq : Leaders.drawMany = drawMany := by
  funext st total n r acc
  exact (draws_eq st total n ⟨r, fresh r⟩ acc).symm

compile_for_exec Leaders.draws as schedule
compile_for_exec Leaders.leaderAt as leaderAt
compile_for_exec SlotBank.leader as leader
compile_for_exec SlotBank.settleFees as settleFees
compile_for_exec SlotBank.finalize as finalize

end Svm.Exec.Schedule
