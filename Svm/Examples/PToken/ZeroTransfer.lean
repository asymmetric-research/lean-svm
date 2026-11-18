import Svm.Examples.PToken.OwnerTransfer

/-! Zero transfers take a separate read-only path that checks the runtime
owner of both token accounts before returning. -/
namespace Svm.Examples.PToken
namespace OwnerPath

/-- The immediate constants used by the ELF are the four little-endian
words of the runtime's token program ID. -/
private theorem token_owner_reads {mem : Memory} {cfg : MemCfg} {addr : U64}
    (owner : mem.ReadSlice cfg addr Pubkey.tokenProgram.bytes) :
    mem.read? cfg addr 8 = some 0x93a165d7e1f6dd06 ∧
    mem.read? cfg (addr+8) 8 = some 0xac79ebce46e1cbd9 ∧
    mem.read? cfg (addr+16) 8 = some 0x91375b5fed85b41c ∧
    mem.read? cfg (addr+24) 8 = some 0xa900ff7e85f58c3a :=
  owner.pubkey

private theorem zero_branch {p : Program} {x : Input} {m : Machine} {length amount balance : U64}
    (code : OwnerCode.Matches p) (entry : Funded x length amount balance 5180 m)
    (signer : x.read p 21017 1 = some 1) (zero : amount = 0) : RunsTo p 3 m (x.At 5638) := by
  obtain ⟨⟨pc, base, memory, frames⟩, r2, _, _⟩ := entry
  unfold Input.read at signer
  sbpf_path (code.block OwnerCode.signature) code.version at 5180 5181 5182 using
    [pc, base, memory, signer, r2, zero]
  apply RunsTo.done
  constructor <;> simp +ground [sbpf, base, memory, frames]

private theorem zero_source {p : Program} {x : Input} {m : Machine} (code : OwnerCode.Matches p)
    (entry : x.At 5638 m) (owner : x.mem.ReadSlice p.memCfg (x.base+48) Pubkey.tokenProgram.bytes) :
    RunsTo p 13 m (x.At 5655) := by
  obtain ⟨pc, base, memory, frames⟩ := entry
  obtain ⟨w0,w1,w2,w3⟩ := token_owner_reads owner
  simp +ground only [UInt64.add_assoc] at w1 w2 w3
  sbpf_path (code.block OwnerCode.zeroSource) code.version at 5638 5639 5640 5642 5643 5644 5646
    5647 5648 5650 5651 5652 5654 using [pc, base, memory, w0,w1,w2,w3]
  apply RunsTo.done
  constructor <;> simp +ground [sbpf, pc, base, memory, frames]

private theorem zero_destination {p : Program} {x : Input} {m : Machine} (code : OwnerCode.Matches p)
    (entry : x.At 5655 m) (owner : x.mem.ReadSlice p.memCfg (x.base+10552) Pubkey.tokenProgram.bytes) :
    RunsTo p 13 m (fun last => last.pc = 3798 ∧ last.getReg 0 = 0 ∧ last.mem = x.mem ∧ last.frames = x.frames) := by
  obtain ⟨pc, base, memory, frames⟩ := entry
  obtain ⟨w0,w1,w2,w3⟩ := token_owner_reads owner
  simp +ground only [UInt64.add_assoc] at w1 w2 w3
  sbpf_path (code.block OwnerCode.zeroDest) code.version at 5655 5656 5658 5659 5660 5662 5663
    5664 5666 5667 5668 5669 5671 using [pc, base, memory, w0,w1,w2,w3]
  apply RunsTo.done
  simp +ground [sbpf, memory, frames]

theorem zero_exit {p : Program} {x : Input} {m : Machine} {len amount balance : U64} {mint owner : Pubkey}
    (code : OwnerCode.Matches p) (entry : x.At 225 m) (outer : x.frames = [])
    (headers : HeaderReads p x) (req : RequestReads p x len amount) (acs : AccountReads p x balance mint owner)
    (signer : x.read p 21017 1 = some 1) (zero : amount = 0) (single : len ≠ 355)
    (sOwner : x.mem.ReadSlice p.memCfg (x.base+48) Pubkey.tokenProgram.bytes)
    (dOwner : x.mem.ReadSlice p.memCfg (x.base+10552) Pubkey.tokenProgram.bytes) :
    ∃ last, ExitsIn p 94 m last ∧ last.getReg 0 = 0 ∧ last.mem = x.mem := by
  have enough : amount ≤ balance := by simp [zero]
  obtain ⟨last, path, pc, status, mem, stack⟩ :=
    (to_signature code entry headers req acs enough single).bind fun _ h =>
    (zero_branch code h signer zero).bind fun _ h =>
    (zero_source code h sOwner).bind fun _ h => zero_destination code h dOwner
  have exit : ExitsIn p 1 last last :=
    ExitsIn.exit_at pc code.returnCode.2.2.2 (by simp [exec, stack.trans outer])
  exact ⟨last, path.then_exit exit, status, mem⟩

end OwnerPath

/-- A canonical zero transfer returns success and the identical transaction context.
This path requires neither a supply invariant nor a bound on the allocation counter. -/
theorem OwnerTransfer.execute_zero {t : TxnCtx} {instr : InstrInfo} (call : OwnerTransfer t instr)
    (invoke : Invoker) (env : ExecEnv) (rp : ReadyProgram) (cu : Nat)
    (flat : SerializeCfg.ofFeatures env.features = AlignedInput.flatCfg)
    (code : OwnerCode.Matches rp.program) (heap : env.heapSize ≤ heapMax) (fuel : heapCost env.heapSize+94 ≤ cu)
    (signed : call.authority.arg.isSigner = true) (zero : call.amount = 0) (token : call.program = Pubkey.tokenProgram) :
    bpfExecute invoke env t instr cu rp false = {txn := t, cu := cu-heapCost env.heapSize-94, result := .ok ()} := by
  obtain ⟨sr, serialized, layout⟩ := AlignedInput.serialize_call instr call.source call.destination call.authority
    call.accounts call.keyLimit call.programKey
  apply bpfExecute_of_exits invoke env t instr rp false cu 94 (flat ▸ serialized) heap fuel
    (fun result => result = {txn := t, cu := cu-heapCost env.heapSize-94, result := .ok ()})
  intro mem r2 input delta
  let x : OwnerPath.Input := ⟨mem, inputRegionStart, []⟩
  have entry : x.At 225 (rp.program.initState (cu-heapCost env.heapSize) mem r2).toMachine :=
    OwnerPath.Input.at_entry code mem _ r2
  have view := input.trans (FlatInput.inputRegions layout.regions t instr)
  obtain ⟨headers, request, acs, signer⟩ := call.reads layout rp.program mem view
  rw [signed] at signer
  have ds : AlignedInput.nextRecord 8 call.source.account.data.size = 10512 := by rw [call.sourceToken.length]; decide
  have dest := layout.destination
  rw [ite_eq_right (call.source.index_ne_of_key_ne call.destination call.distinct), ds] at dest
  have so := layout.source.ownerBytes
  have do_ := dest.ownerBytes
  rw [call.sourceToken.owned, token] at so
  rw [call.destToken.owned, token] at do_
  obtain ⟨last, exit, ok, same⟩ := OwnerPath.zero_exit code entry rfl headers request acs signer zero
    call.length_ne_multisig (FlatInput.reads_slice view _ so (by decide)) (FlatInput.reads_slice view _ do_ (by decide))
  have original := AlignedOutput.writeback_original layout.regions AlignedInput.flatCfg instr t mem false input delta
  have wrote := original.trans (AlignedOutput.roundtrip_of_layout instr call.source call.destination call.authority
    call.accounts layout.toThreeLayout ⟨call.sourceToken.lamports, by rw [call.sourceToken.length]; decide⟩
    ⟨call.destToken.lamports, by rw [call.destToken.length]; decide⟩ call.authorityFits)
  refine ⟨last, exit, ?_⟩
  rw [flat]
  exact bpfReturn_ok _ ok (same ▸ wrote)

end Svm.Examples.PToken
