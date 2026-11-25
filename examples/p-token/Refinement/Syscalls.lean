import Refinement.Machine
import Svm.Proof.SyscallTrace
import ProofVM.Proof.Syscalls

set_option autoImplicit false

/-! The contracts used inside the ptoken branch's handler proofs follow from the
actual runtime on main, even when a syscall grows an account region. -/
namespace Svm.VMRefinement

def sysvars (s : SysvarCache) : ProofVM.SysvarCache :=
  ⟨s.clock, s.epochSchedule, s.epochRewards, s.rent, s.slotHashes, s.stakeHistory,
    s.lastRestartSlot, s.recentBlockhashes⟩

def env (e : SysEnv) : ProofVM.SysEnv := ⟨sysvars e.sysvars, config e.memCfg⟩

private theorem lookup (sv : SysvarCache) (id : ByteArray) :
    (sysvars sv).byId id = sv.byId id := rfl

private theorem loc_translate {m : Memory} {c : MemCfg} {v n : Nat} {w : Bool} {l : Loc}
    (h : m.translate c (UInt64.ofNat v) n w = some l) :
    (memory m).translate (config c) (BitVec.ofNat 64 v) n w = some (location l) := by
  have same := translate m c (UInt64.ofNat v) n w
  simpa only [h, Option.map_some, UInt64.toBitVec_ofNat'] using same.symm

private theorem grow_twice (m : Memory) (c : MemCfg) (v n : Nat) :
    memory ((m.growForWrite c (UInt64.ofNat v) n).growForWrite c (UInt64.ofNat v) n) =
      ((memory m).growForWrite (config c) (BitVec.ofNat 64 v) n).growForWrite (config c) (BitVec.ofNat 64 v) n := by
  simp only [grow, UInt64.toBitVec_ofNat']

private theorem memset {c : MemCfg} {m last : Machine} (h : Memset c m last) :
    ProofVM.Memset (config c) (machine m) (machine last) := by
  unfold Memset at h
  unfold ProofVM.Memset
  simp only [reg, UInt64.toNat_toBitVec, show (machine m).mem = memory m.mem from rfl]
  rcases h with ⟨zero, rfl⟩ | ⟨l, where_, rfl⟩
  · exact Or.inl ⟨zero, setReg m 0 0⟩
  · right
    refine ⟨location l, ?_, ?_⟩
    · simpa only [grow, UInt64.toBitVec_ofNat'] using loc_translate where_
    · rw [← grow_twice]
      simp only [setMem, setReg, setBytes, location, bytes]; rfl

private theorem sysvar {e : SysEnv} {m last : Machine} (h : GetSysvar e m last) :
    ProofVM.GetSysvar (env e) (machine m) (machine last) := by
  unfold GetSysvar at h
  unfold ProofVM.GetSysvar
  simp only [env, reg, UInt64.toNat_toBitVec, show (machine m).mem = memory m.mem from rfl]
  obtain ⟨l, id, dst, src, result⟩ := h
  refine ⟨location l, location id, by simpa only [grow, UInt64.toBitVec_ofNat'] using loc_translate dst,
    by simpa only [grow, UInt64.toBitVec_ofNat'] using loc_translate src, ?_⟩
  rw [← grow_twice, show (location id).region = region id.region from rfl,
    show (location l).region = region l.region from rfl, bytes, bytes, lookup]
  simp only [location]
  split at result <;> rename_i found
  · rw [found, result, setReg, setMem]; rfl
  · simp only [found]
    split at result <;> rename_i bound
    · rw [ite_eq_left bound, result, setReg, setMem]; rfl
    · rw [ite_eq_right bound, result, setReg, setMem, setBytes]; rfl

theorem syscall {k : U32} {e e' : SysEnv} {m last : Machine} (h : Sys k e m e' last) :
    ProofVM.Sys k.toBitVec (env e) (machine m) (env e') (machine last) := by
  have quiet : k.toBitVec ∈ ProofVM.quietSyscalls ↔ k ∈ quietSyscalls := by
    simp [ProofVM.quietSyscalls, quietSyscalls, ← UInt32.toBitVec_inj]
  have abort : k.toBitVec ∈ ProofVM.abortSyscalls ↔ k ∈ abortSyscalls := by
    simp [ProofVM.abortSyscalls, abortSyscalls, ← UInt32.toBitVec_inj]
  simp only [ProofVM.Sys, quiet, abort,
    show k.toBitVec = ProofVM.memsetKey ↔ k = memsetKey from UInt32.toBitVec_inj,
    show k.toBitVec = ProofVM.getSysvarKey ↔ k = getSysvarKey from UInt32.toBitVec_inj]
  unfold Sys at h
  split at h <;> rename_i a
  · obtain ⟨rfl, v, rfl⟩ := h
    rw [ite_eq_left a]; exact ⟨rfl, v.toBitVec, setReg m 0 v⟩
  rw [ite_eq_right a]
  split at h <;> rename_i b
  · exact h.elim
  rw [ite_eq_right b]
  split at h <;> rename_i c
  · obtain ⟨rfl, hm⟩ := h
    rw [ite_eq_left c]; exact ⟨rfl, memset hm⟩
  rw [ite_eq_right c]
  split at h <;> rename_i d
  · rw [ite_eq_left d, reg]; intro nonzero
    obtain ⟨rfl, h⟩ := h nonzero
    exact ⟨rfl, sysvar h⟩
  rw [ite_eq_right d]; trivial

end Svm.VMRefinement
