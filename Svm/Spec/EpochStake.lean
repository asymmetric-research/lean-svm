import Svm.Spec.Txn.Cost
import Svm.Spec.Leaders

/-! Epoch snapshots and the stake history arithmetic (`fd_stakes.c`).
`stakeOrder = none` denotes a sparse account dump, not an empty stake set. -/
namespace Svm.Epoch

def u64Max : Nat := 2^64-1

structure Delegation where
  key : Pubkey
  vote : Pubkey
  amount : Nat
  activation : Nat
  deactivation : Nat
  observed : Nat
  balance : Nat
  size : Nat

/-- Decode the on-chain delegation. Both epochs are little-endian u64s;
only `u64Max` denotes bootstrap activation or no scheduled deactivation. -/
def delegation? (key : Pubkey) (a : Account) : Option Delegation := do
  let d := a.data
  guard (a.owner == Pubkey.stakeProgram && a.lamports != 0 && d.size ≥ 197 && loadLE d 0 4 == 2)
  let vote ← Pubkey.ofBytes? (d.extract 124 156)
  return ⟨key, vote, loadLE d 156 8, loadLE d 164 8, loadLE d 172 8,
          loadLE d 188 8, a.lamports, d.size⟩

structure Status where
  effective : Nat := 0
  activating : Nat := 0
  deactivating : Nat := 0
  deriving Inhabited, BEq

structure Entry extends Status where
  epoch : Nat
  deriving Inhabited

def history (data : ByteArray) : Option (Array Entry) := do
  let n := loadLE data 0 8
  guard (data.size ≥ 8+32*n && n ≤ 512)
  return (Array.range n).map fun i =>
    let field := fun j => loadLE data (8+32*i+8*j) 8
    ⟨⟨field 1, field 2, field 3⟩, field 0⟩

def insertHistory (es : Array Entry) (e : Entry) : Array Entry :=
  let i := es.findIdx (fun x => x.epoch ≤ e.epoch)
  let found := (es[i]?.map (·.epoch)) == some e.epoch
  ((es.extract 0 i ++ #[e]) ++ es.extract (i + if found then 1 else 0) es.size).extract 0 512

def encodeHistory (es : Array Entry) : ByteArray := Id.run do
  let mut d := storeLE ⟨Array.replicate (8+32*512) 0⟩ 0 es.size 8
  for i in [:es.size] do
    let e := es[i]!
    for (x,j) in #[e.epoch,e.effective,e.activating,e.deactivating].zipIdx do
      d := storeLE d (8+32*i+8*j) x 8
  return d

private def query (es : Array Entry) (epoch : Nat) : Option Entry := do
  let first ← es[0]?
  guard (epoch ≤ first.epoch)
  es[first.epoch-epoch]?

-- SIMD-0391: apply the warmup/cooldown rate in basis points with a
-- saturating u128 numerator and a minimum increase/decrease of one lamport.
private def allowance (epoch change portion cluster effective : Nat) : Nat :=
  let rate := if epoch ≥ change then 900 else 2500
  max 1 (min portion ((min (2^128-1) (portion*effective*rate)) / (cluster*10000)))

def status (s : Delegation) (target change : Nat) (es : Array Entry) : Status := Id.run do
  let mut eff := 0
  let mut act := 0
  if s.activation == u64Max then eff := s.amount
  else if s.activation != s.deactivation && target ≥ s.activation then
    act := s.amount
    if target > s.activation then
      if (query es s.activation).isNone then eff := s.amount
      else
        for j in [:min es.size (min target s.deactivation - s.activation)] do
          let ep := s.activation+j
          let some h := query es ep | break
          if h.activating == 0 || eff == s.amount then break
          eff := min s.amount (eff + allowance (ep+1) change (s.amount-eff) h.activating h.effective)
      act := s.amount-eff
  if target < s.deactivation then return ⟨eff,act,0⟩
  if target == s.deactivation then return ⟨eff,0,eff⟩
  if (query es s.deactivation).isNone then return {}
  for j in [:min es.size (target-s.deactivation)] do
    let ep := s.deactivation+j
    let some h := query es ep | break
    if h.deactivating == 0 || eff == 0 then break
    eff := eff - allowance (ep+1) change eff h.deactivating h.effective
  return ⟨eff,0,eff⟩

structure Validator extends VoteStake where
  commission : Nat
  collector : Pubkey
  pending : Nat
  credits : Array Vote.EpochCredits
  deriving Inhabited

structure Payout where
  key : Pubkey
  credits : Nat
  inflation : Nat
  blockFees : Nat

structure Inputs where
  -- SIMD-0149 concerns the snapshot encoding. Replay consumes decoded stake
  -- accounts and vote snapshots; it does not read or write bank snapshot archives.
  /-- Preferred stake traversal order in a complete world; membership comes
  from the live account store. Sparse replay lacks this capability. -/
  stakeOrder : Option (Array Pubkey) := none
  height : Option Nat := none
  t1 : Array Validator := #[]
  t2 : Array Validator := #[]
  t3 : Array Validator := #[]
  genesisSlotsPerYear : Option Float := none
  -- Initial, terminal, taper, foundation, and foundation term from genesis.
  inflation : Option (Array Float) := none
  plan : Option (Array (Array Payout)) := none
  /-- The bank knows the state of all feature accounts, including absences. -/
  featuresComplete : Bool := false
  /-- The T−3 through T−5 validator sets for earlier certified slots. -/
  previousLeaders : List (Nat × Array VoteStake) := []

end Svm.Epoch
