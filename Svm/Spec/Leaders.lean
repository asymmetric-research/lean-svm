import Svm.Spec.Crypto.ChaCha20
import Svm.Spec.Runtime.Pubkey

/-!
# Leader schedule

Models: Firedancer `fd_epoch_leaders_new` (`src/flamenco/leaders/fd_leaders.c`),
`fd_stake_weights_by_node` (`src/flamenco/stakes/fd_stakes.c`),
`fd_wsample_sample` (`src/ballet/wsample`).
Agave: `leader-schedule/src/lib.rs` (`stake_weighted_slot_leaders`).

The leaders of an epoch are drawn at random, in proportion to stake, from
the vote accounts staked two epochs earlier. SIMD-0180 draws by vote
address, so two vote accounts sharing one identity remain separate. The draw is seeded by the
epoch number, so every validator computes the same schedule.  Each draw
leads four consecutive slots.

SIMD-0332 changes the shuffle for Turbine retransmission, not the leader
schedule: this draw still uses ChaCha20.

Not modelled: the geo-aware reordering of SIMD-0675
(`geo_aware_leader_schedule`).
-/

namespace Svm

/-- A staked vote account as the epoch stakes record it. -/
structure VoteStake where
  vote : Pubkey
  node : Pubkey
  stake : Nat
  blockRevenueCollector : Pubkey
  blockRevenueCommissionBps : Nat := 10000
  /-- The compressed BLS public key the account had registered, if it is a
  valid one (a point of the prime-order subgroup other than infinity). -/
  blsPubkey : Option ByteArray := none

namespace Leaders

/-- `NUM_CONSECUTIVE_LEADER_SLOTS`. -/
def slotsPerRotation : Nat := 4

/-- Lexicographic order on addresses. -/
def keyLt (a b : Pubkey) : Bool :=
  (List.range 32).findSome? (fun i =>
    let x := a.bytes.get! i
    let y := b.bytes.get! i
    if x < y then some true else if x > y then some false else none) == some true

/-- Insertion into a list ordered by stake, then vote address, both
descending. -/
def insertSorted (s : VoteStake) : List VoteStake → List VoteStake
  | [] => [s]
  | x :: rest =>
    if s.stake > x.stake || (s.stake = x.stake && keyLt x.vote s.vote) then s :: x :: rest
    else x :: insertSorted s rest

/-- The staked vote accounts in the order the draw uses. -/
def ordered (stakes : Array VoteStake) : Array VoteStake :=
  (stakes.foldl (fun acc s => if s.stake = 0 then acc else insertSorted s acc) []).toArray

/-- The account whose stake interval contains `x`, counting stakes in
order. -/
def pick (stakes : Array VoteStake) (x : Nat) : Option VoteStake :=
  (stakes.foldl (init := (x, (none : Option VoteStake))) fun (left, found) s =>
    if found.isSome then (left, found)
    else if left < s.stake then (left, some s) else (left - s.stake, none)).2

/-- The seed of an epoch's draw: the epoch number, zero padded. -/
def seed (epoch : Nat) : ByteArray :=
  ByteArray.mk ((Array.range 32).map fun i => UInt8.ofNat (if i < 8 then epoch / 256 ^ i % 256 else 0))

/-- `n` more draws from stakes totalling `total`. -/
def drawMany (st : Array VoteStake) (total : Nat) :
    Nat → Crypto.ChaCha20.Rng → Array VoteStake → Option (Array VoteStake)
  | 0, _, acc => some acc
  | n + 1, rng, acc => do
    let (x, rng) ← rng.roll total 256
    let s ← pick st x
    drawMany st total n rng (acc.push s)

/-- The first `n` draws of an epoch's schedule. -/
def draws (stakes : Array VoteStake) (epoch n : Nat) : Option (Array VoteStake) :=
  let st := ordered stakes
  let total := st.foldl (· + ·.stake) 0
  if total = 0 || total ≥ 2 ^ 64 then none
  else drawMany st total n { key := seed epoch } #[]

/-- The leader of the slot at offset `slotIndex` in its epoch. -/
def leaderAt (stakes : Array VoteStake) (epoch slotIndex : Nat) : Option VoteStake := do
  let ds ← draws stakes epoch (slotIndex / slotsPerRotation + 1)
  ds.back?

end Leaders
end Svm
