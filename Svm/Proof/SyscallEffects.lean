import Svm.Spec.Runtime.Executor

/-! Syscall effects and execution traces for sBPF proofs. Ported from Carlo
Collodel’s syscall semantics at ptoken commit 2f89efb to the word VM. -/

namespace Svm

/-- Syscalls that return and change nothing of the machine but r0: the
logging syscalls `sol_log_`, `sol_log_64_`, `sol_log_compute_units_` and
`sol_log_pubkey`, and `sol_set_return_data` (what a transaction returns is
not part of the machine). -/
def quietSyscalls : List U32 :=
  [0x207559bd, 0x5c2a3178, 0x52ba5096, 0x7ef088ca, 0xa226d3eb]

/-- Syscalls that do not return: `abort`, `sol_panic_`. -/
def abortSyscalls : List U32 := [0xb6fc1a11, 0x686093bb]

-- The numbers are the keys of those names.
#guard quietSyscalls.map (·.toNat) ==
  ["sol_log_", "sol_log_64_", "sol_log_compute_units_", "sol_log_pubkey",
    "sol_set_return_data"].map fun n => (symbolKey n).toNat
#guard abortSyscalls.map (·.toNat) == ["abort", "sol_panic_"].map fun n => (symbolKey n).toNat

/-- `sol_memset_`. -/
def memsetKey : U32 := 0x3770fb22

#guard memsetKey.toNat == (symbolKey "sol_memset_").toNat

/-- `sol_get_sysvar`. -/
def getSysvarKey : U32 := 0x13c1b505

#guard getSysvarKey.toNat == (symbolKey "sol_get_sysvar").toNat

/-- What a syscall can depend on that the machine does not hold: the
sysvars, and how the memory is mapped. -/
structure SysEnv where
  sysvars : SysvarCache
  memCfg : MemCfg

/-- The sysvar with the 32-byte id `id`, if the runtime has it (the
sysvars `sol_get_sysvar` serves). -/
def SysvarCache.byId (sv : SysvarCache) (id : ByteArray) : Option ByteArray :=
  if id = Pubkey.sysvarClock.bytes then sv.clock
  else if id = Pubkey.sysvarEpochSchedule.bytes then sv.epochSchedule
  else if id = Pubkey.sysvarEpochRewards.bytes then sv.epochRewards
  else if id = Pubkey.sysvarRent.bytes then sv.rent
  else if id = Pubkey.sysvarSlotHashes.bytes then sv.slotHashes
  else if id = Pubkey.sysvarStakeHistory.bytes then sv.stakeHistory
  else if id = Pubkey.sysvarLastRestartSlot.bytes then sv.lastRestartSlot
  else none

/-- What `sol_memset_` does to the machine it is called in (r1 the
address, r2 the byte, r3 the length), with the memory map's configuration
`cfg`: r0 is 0 and, unless the length is 0, the bytes at the place the
range is mapped to are that byte.  (This is what the specification's
`Sys.memset` does when it succeeds, `Sys.memset_within`.) -/
def Memset (cfg : MemCfg) (m₁ m₂ : Machine) : Prop :=
  let dst := UInt64.ofNat (m₁.getReg 1).toNat
  let c := UInt8.ofNat ((m₁.getReg 2).toNat % 256)
  let sz := (m₁.getReg 3).toNat
  let g := (m₁.mem.growForWrite cfg dst sz).growForWrite cfg dst sz
  (sz = 0 ∧ m₂ = m₁.setReg 0 0) ∨
    ∃ l : Loc, g.translate cfg dst sz true = some l ∧
      m₂ = (m₁.setReg 0 0).setMem (g.setBytes l.region
        ((ByteArray.mk (Array.replicate sz c)).copySlice 0 (g.bytes l.region) l.off
          (ByteArray.mk (Array.replicate sz c)).size))

/-- What `sol_get_sysvar` does to the machine it is called in (r1 the
address of the sysvar's id, r2 the address to write to, r3 the offset in
the sysvar's data, r4 the length), where the length is not 0: r0 is 2 if
the runtime has no such sysvar, 1 if its data is shorter than asked for,
and otherwise 0 with the bytes written where the range is mapped to.
(This is what the specification's `Sys.getSysvar` does when it succeeds,
`Sys.getSysvar_within`.) -/
def GetSysvar (E : SysEnv) (m₁ m₂ : Machine) : Prop :=
  let idAddr := UInt64.ofNat (m₁.getReg 1).toNat
  let out := UInt64.ofNat (m₁.getReg 2).toNat
  let offset := (m₁.getReg 3).toNat
  let sz := (m₁.getReg 4).toNat
  let g := (m₁.mem.growForWrite E.memCfg out sz).growForWrite E.memCfg out sz
  ∃ l idLoc : Loc, g.translate E.memCfg out sz true = some l ∧
    g.translate E.memCfg idAddr 32 false = some idLoc ∧
    match E.sysvars.byId ((g.bytes idLoc.region).extract idLoc.off (idLoc.off + 32)) with
    | none => m₂ = (m₁.setMem g).setReg 0 2
    | some data =>
      if offset + sz > data.size then m₂ = (m₁.setMem g).setReg 0 1
      else m₂ = (m₁.setMem (g.setBytes l.region
        ((data.extract offset (offset + sz)).copySlice 0 (g.bytes l.region) l.off
          (data.extract offset (offset + sz)).size))).setReg 0 0

/-- The sysvar `id` is there, with at least `offset + sz` bytes: what
`sol_get_sysvar` needs to return 0. -/
def SysEnv.Serves (E : SysEnv) (id : ByteArray) (offset sz : Nat) : Prop :=
  match E.sysvars.byId id with
  | none => False
  | some data => offset + sz ≤ data.size

instance SysEnv.decidableServes (E : SysEnv) (id : ByteArray) (offset sz : Nat) :
    Decidable (E.Serves id offset sz) := by
  unfold SysEnv.Serves
  cases E.sysvars.byId id with
  | none => exact isFalse (fun h => h)
  | some data => exact inferInstanceAs (Decidable (offset + sz ≤ data.size))

/-- The `sz` bytes at `offset` of the sysvar `id`: what `sol_get_sysvar`
writes, when the sysvar is served. -/
def SysEnv.sysvarRead (E : SysEnv) (id : ByteArray) (offset sz : Nat) : ByteArray :=
  ((E.sysvars.byId id).getD ByteArray.empty).extract offset (offset + sz)

theorem SysEnv.size_sysvarRead {E : SysEnv} {id : ByteArray} {offset sz : Nat}
    (h : E.Serves id offset sz) : (E.sysvarRead id offset sz).size = sz := by
  unfold SysEnv.Serves at h
  unfold SysEnv.sysvarRead
  cases hd : E.sysvars.byId id with
  | none => rw [hd] at h; exact h.elim
  | some data =>
    rw [hd] at h
    simp only [Option.getD_some, ByteArray.size_extract]
    omega

/-- What the syscall `key` may do: from the environment `E` and the
machine `m₁` it is called in, to the environment `E'` and the machine `m₂`
the program continues in. -/
def Sys (key : U32) (E : SysEnv) (m₁ : Machine) (E' : SysEnv) (m₂ : Machine) : Prop :=
  if key ∈ quietSyscalls then E' = E ∧ ∃ v, m₂ = m₁.setReg 0 v
  else if key ∈ abortSyscalls then False
  else if key = memsetKey then E' = E ∧ Memset E.memCfg m₁ m₂
  else if key = getSysvarKey then (m₁.getReg 4).toNat ≠ 0 → E' = E ∧ GetSysvar E m₁ m₂
  else True

/-- A run to the program's return in which syscalls are steps. -/
inductive ExitsInS (p : Program) : SysEnv → Nat → Machine → Machine → Prop where
  | exit {E : SysEnv} {m m' : Machine} {i : Instr} :
      p.instrAt m.pc = some i → exec p m i = .exit m' → ExitsInS p E 1 m m'
  | next {E : SysEnv} {m m₁ m' : Machine} {i : Instr} {n : Nat} :
      p.instrAt m.pc = some i → exec p m i = .next m₁ → ExitsInS p E n m₁ m' →
      ExitsInS p E (n + 1) m m'
  | sys {E E' : SysEnv} {m m₁ m₂ m' : Machine} {i : Instr} {key : U32} {n : Nat} :
      p.instrAt m.pc = some i → exec p m i = .syscall key m₁ → Sys key E m₁ E' m₂ →
      ExitsInS p E' n m₂ m' → ExitsInS p E (n + 1) m m'


/-- A syscall handler that does no more than `Sys` allows, where `envOf`
says what environment a state of the handler stands for. -/
def SyscallHandler.Within {σ : Type} (h : SyscallHandler σ) (envOf : σ → SysEnv) : Prop :=
  ∀ key s env s' env', h key s env = .ok s' env' →
    Sys key (envOf env) s.toMachine (envOf env') s'.toMachine


end Svm
