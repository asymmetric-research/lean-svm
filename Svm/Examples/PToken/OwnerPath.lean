import Svm.Examples.PToken.OwnerCode

/-! Read-only execution from the entrypoint to the non-native balance stores.
Each cut point records just the registers live in the next block. -/
namespace Svm.Examples.PToken.OwnerPath

/-- State shared by every read-only block before the amount stores. -/
structure Input where
  mem : Memory
  base : U64
  frames : List Frame

structure Input.At (x : Input) (pc : Nat) (m : Machine) : Prop where
  pcEq : m.pc = pc
  baseEq : m.getReg 1 = x.base
  memEq : m.mem = x.mem
  framesEq : m.frames = x.frames

theorem Input.at_entry {p : Program} (code : OwnerCode.Matches p) (mem : Memory) (cu : Nat) (r2 : U64) :
    (Input.mk mem inputRegionStart []).At 225 (p.initState cu mem r2).toMachine :=
  ⟨code.entryPc, by simp [Program.initState, Machine.getReg], rfl, rfl⟩

def Input.read (x : Input) (p : Program) (offset : U64) (n : Nat) := x.mem.read? p.memCfg (x.base+offset) n

structure HeaderReads (p : Program) (x : Input) : Prop where
  count : x.mem.read? p.memCfg x.base 1 = some 3
  sourceLength : x.read p 88 8 = some 165
  destMarker : x.read p 10512 1 = some 255
  destLength : x.read p 10592 8 = some 165
  authorityMarker : x.read p 21016 1 = some 255

theorem select_three {p : Program} {x : Input} {m : Machine}
    (code : OwnerCode.Matches p) (entry : x.At 225 m) (read : HeaderReads p x) :
    RunsTo p 10 m (x.At 4281) := by
  obtain ⟨pc, base, memory, frames⟩ := entry
  obtain ⟨count, sl, dm, dl, am⟩ := read
  unfold Input.read at sl dm dl am
  sbpf_path (code.block OwnerCode.entry) code.version at 225 226 using [pc, base, memory, count]
  sbpf_path (code.block OwnerCode.headers) code.version at 336 337 338 339 340 341 342 343 using
    [pc, base, memory, sl, dm, dl, am]
  apply RunsTo.done
  constructor <;> simp +ground [sbpf, base, memory, frames]

/-- The program rounds the authority's data length up to eight before reading
the instruction trailer. Offsets below use the base after this adjustment. -/
def padded (length : U64) : U64 := (length + 7) &&& 0xfffffffffffffff8

structure RequestReads (p : Program) (x : Input) (authorityLen amount : U64) : Prop where
  authorityLength : x.read p 21096 8 = some authorityLen
  length : x.mem.read? p.memCfg (x.base + padded authorityLen + 31352) 8 = some 9
  tag : x.mem.read? p.memCfg (x.base + padded authorityLen + 31360) 1 = some 3
  amountWord : x.mem.read? p.memCfg (x.base + padded authorityLen + 31361) 8 = some amount

structure Parsed (x : Input) (length : U64) (pc : Nat) (m : Machine) : Prop extends x.At pc m where
  dataBase : m.getReg 2 = x.base + padded length
  authorityLen : m.getReg 4 = length

theorem parse_request {p : Program} {x : Input} {m : Machine} {len amount : U64}
    (code : OwnerCode.Matches p) (entry : x.At 4281 m) (read : RequestReads p x len amount) :
    RunsTo p 12 m (Parsed x len 4293) := by
  obtain ⟨pc, base, memory, frames⟩ := entry
  obtain ⟨alen, size, tag, _⟩ := read
  unfold Input.read at alen
  unfold padded at size tag
  sbpf_path (code.block OwnerCode.parse) code.version at 4281 4282 4283 4284 4285 4286 4287 4288 4289 4290 4291 4292 using
    [pc, base, memory, alen, size, tag]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp +ground [sbpf, pc, base, memory, frames, padded]

structure AccountReads (p : Program) (x : Input) (balance : U64) (mint owner : Pubkey) : Prop where
  sourceState : x.read p 204 1 = some 1
  destState : x.read p 10708 1 = some 1
  sourceBalance : x.read p 160 8 = some balance
  sourceMint : x.mem.ReadSlice p.memCfg (x.base+96) mint.bytes
  destMint : x.mem.ReadSlice p.memCfg (x.base+10600) mint.bytes
  delegateTag : x.read p 168 1 = some 0
  sourceOwner : x.mem.ReadSlice p.memCfg (x.base+128) owner.bytes
  authorityKey : x.mem.ReadSlice p.memCfg (x.base+21024) owner.bytes

theorem check_states {p : Program} {x : Input} {m : Machine} {len balance : U64} {mint owner : Pubkey}
    (code : OwnerCode.Matches p) (entry : Parsed x len 4293 m) (read : AccountReads p x balance mint owner) :
    RunsTo p 10 m (Parsed x len 4303) := by
  obtain ⟨⟨pc, base, memory, frames⟩, r2, r4⟩ := entry
  have s := read.sourceState
  have d := read.destState
  unfold Input.read at s d
  sbpf_path (code.block OwnerCode.states) code.version at 4293 4294 4295 4296 4297 4298 4299 4300 4301 4302 using
    [pc, base, memory, s, d]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp +ground [sbpf, pc, base, memory, frames, r2, r4]

structure Funded (x : Input) (len amount balance : U64) (pc : Nat) (m : Machine) : Prop extends x.At pc m where
  amountReg : m.getReg 2 = amount
  balanceReg : m.getReg 3 = balance
  authorityLen : m.getReg 4 = len

theorem check_funds {p : Program} {x : Input} {m : Machine} {len amount balance : U64} {mint owner : Pubkey}
    (code : OwnerCode.Matches p) (entry : Parsed x len 4303 m)
    (req : RequestReads p x len amount) (read : AccountReads p x balance mint owner)
    (enough : amount ≤ balance) : RunsTo p 4 m (Funded x len amount balance 4307) := by
  obtain ⟨⟨pc, base, memory, frames⟩, r2, r4⟩ := entry
  have a := req.amountWord
  have b := read.sourceBalance
  unfold Input.read at b
  have ge := Std.not_lt_of_ge enough
  sbpf_path (code.block OwnerCode.funds) code.version at 4303 4304 4305 4306 using [pc, base, memory, r2, a, b, ge]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp +ground [sbpf, pc, base, memory, frames, r4]

theorem check_mint {p : Program} {x : Input} {m : Machine} {len amount balance : U64} {mint owner : Pubkey}
    (code : OwnerCode.Matches p) (entry : Funded x len amount balance 4307 m)
    (read : AccountReads p x balance mint owner) : RunsTo p 12 m (Funded x len amount balance 4319) := by
  obtain ⟨⟨pc, base, memory, frames⟩, r2, r3, r4⟩ := entry
  obtain ⟨s0,s1,s2,s3⟩ := read.sourceMint.pubkey
  obtain ⟨d0,d1,d2,d3⟩ := read.destMint.pubkey
  simp +ground only [UInt64.add_assoc] at s1 s2 s3 d1 d2 d3
  sbpf_path (code.block OwnerCode.mint) code.version at 4307 4308 4309 4310 4311 4312 4313 4314 4315 4316 4317 4318 using
    [pc, base, memory, s0,s1,s2,s3,d0,d1,d2,d3]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp +ground [sbpf, pc, base, memory, frames, r2, r3, r4]

theorem check_owner {p : Program} {x : Input} {m : Machine} {len amount balance : U64} {mint owner : Pubkey}
    (code : OwnerCode.Matches p) (entry : Funded x len amount balance 4319 m)
    (read : AccountReads p x balance mint owner) (single : len ≠ 355) :
    RunsTo p 16 m (Funded x len amount balance 5180) := by
  obtain ⟨⟨pc, base, memory, frames⟩, r2, r3, r4⟩ := entry
  have delegate := read.delegateTag
  unfold Input.read at delegate
  obtain ⟨s0,s1,s2,s3⟩ := read.sourceOwner.pubkey
  obtain ⟨a0,a1,a2,a3⟩ := read.authorityKey.pubkey
  simp +ground only [UInt64.add_assoc] at s1 s2 s3 a1 a2 a3
  sbpf_path (code.block OwnerCode.delegate) code.version at 4319 4320 4321 using [pc, base, memory, delegate, a0]
  sbpf_path (code.block OwnerCode.owner) code.version at 4784 4785 4786 4787 4788 4789 4790 4791 4792 4793 4794 4795 4796 using
    [pc, base, memory, r4, single, s0,s1,s2,s3,a1,a2,a3]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp +ground [sbpf, base, memory, frames, r2, r3, r4]

structure StoreEntry (x : Input) (amount balance : U64) (m : Machine) : Prop extends x.At 5183 m where
  amountReg : m.getReg 2 = amount
  balanceReg : m.getReg 3 = balance

theorem check_signature {p : Program} {x : Input} {m : Machine} {len amount balance : U64}
    (code : OwnerCode.Matches p) (entry : Funded x len amount balance 5180 m)
    (signer : x.read p 21017 1 = some 1) (positive : amount ≠ 0) :
    RunsTo p 3 m (StoreEntry x amount balance) := by
  obtain ⟨⟨pc, base, memory, frames⟩, r2, r3, r4⟩ := entry
  unfold Input.read at signer
  sbpf_path (code.block OwnerCode.signature) code.version at 5180 5181 5182 using [pc, base, memory, signer, r2, positive]
  apply RunsTo.done
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp +ground [sbpf, pc, base, memory, frames, r2, r3]

theorem to_funds {p : Program} {x : Input} {m : Machine} {len amount balance : U64} {mint owner : Pubkey}
    (code : OwnerCode.Matches p) (entry : x.At 225 m) (headers : HeaderReads p x)
    (request : RequestReads p x len amount) (accounts : AccountReads p x balance mint owner) :
    RunsTo p 32 m (Parsed x len 4303) :=
  (select_three code entry headers).bind fun _ h =>
  (parse_request code h request).bind fun _ h =>
  check_states code h accounts

theorem to_signature {p : Program} {x : Input} {m : Machine} {len amount balance : U64} {mint owner : Pubkey}
    (code : OwnerCode.Matches p) (entry : x.At 225 m) (headers : HeaderReads p x)
    (request : RequestReads p x len amount) (accounts : AccountReads p x balance mint owner)
    (enough : amount ≤ balance) (single : len ≠ 355) :
    RunsTo p 64 m (Funded x len amount balance 5180) := by
  exact (to_funds code entry headers request accounts).bind fun _ h =>
    (check_funds code h request accounts enough).bind fun _ h =>
    (check_mint code h accounts).bind fun _ h =>
    check_owner code h accounts single

theorem to_stores {p : Program} {x : Input} {m : Machine} {len amount balance : U64} {mint owner : Pubkey}
    (code : OwnerCode.Matches p) (entry : x.At 225 m) (headers : HeaderReads p x)
    (request : RequestReads p x len amount) (accounts : AccountReads p x balance mint owner)
    (signer : x.read p 21017 1 = some 1) (enough : amount ≤ balance) (positive : amount ≠ 0) (single : len ≠ 355) :
    RunsTo p 67 m (StoreEntry x amount balance) := by
  exact (to_signature code entry headers request accounts enough single).bind fun _ h =>
    check_signature code h signer positive

/-- On insufficient funds the guard branches to the error handler with the
original memory and call frames. -/
theorem insufficient_funds {p : Program} {x : Input} {m : Machine} {len amount balance : U64} {mint owner : Pubkey}
    (code : OwnerCode.Matches p) (entry : Parsed x len 4303 m)
    (req : RequestReads p x len amount) (read : AccountReads p x balance mint owner)
    (short : balance < amount) : RunsTo p 4 m (x.At 5078) := by
  obtain ⟨⟨pc, base, memory, frames⟩, r2, _⟩ := entry
  have a := req.amountWord
  have b := read.sourceBalance
  unfold Input.read at b
  sbpf_path (code.block OwnerCode.funds) code.version at 4303 4304 4305 4306 using [pc, base, memory, r2, a, b, short]
  apply RunsTo.done
  constructor <;> simp +ground [sbpf, base, memory, frames]

/-- On a missing owner signature the VM takes the rejection branch before
choosing either the positive or the zero transfer path. -/
theorem missing_signature {p : Program} {x : Input} {m : Machine} {len amount balance : U64}
    (code : OwnerCode.Matches p) (entry : Funded x len amount balance 5180 m)
    (signer : x.read p 21017 1 = some 0) : RunsTo p 2 m (x.At 6159) := by
  obtain ⟨⟨pc, base, memory, frames⟩, _, _, _⟩ := entry
  unfold Input.read at signer
  sbpf_path (code.block OwnerCode.signature) code.version at 5180 5181 using [pc, base, memory, signer]
  apply RunsTo.done
  constructor <;> simp +ground [sbpf, base, memory, frames]

end Svm.Examples.PToken.OwnerPath
