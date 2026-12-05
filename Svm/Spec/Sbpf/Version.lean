/-!
# sBPF versions and version-gated features

Models: Firedancer `src/ballet/sbpf/fd_sbpf_loader.h` (`fd_sbpf_*_enabled`)
and `src/flamenco/vm/fd_vm_private.h` (`FD_VM_SBPF_*`).
Agave: `anza-xyz/sbpf` `src/program.rs` (`SBPFVersion`).
-/

namespace Svm

inductive SbpfVersion where
  | v0 | v1 | v2 | v3 | v4
  deriving DecidableEq, Repr, Inhabited

namespace SbpfVersion

def toNat : SbpfVersion → Nat
  | v0 => 0 | v1 => 1 | v2 => 2 | v3 => 3 | v4 => 4

def ofNat? : Nat → Option SbpfVersion
  | 0 => some v0 | 1 => some v1 | 2 => some v2 | 3 => some v3 | 4 => some v4
  | _ => none

/-- `v >= V3`. -/
def geV3 : SbpfVersion → Bool
  | v3 | v4 => true
  | _ => false

/-! SIMD-0166: v1 and v2 programs adjust r10 themselves. SIMD-0377 v3
uses fixed frames again, without the v0 gaps. -/
def manualStackFrameBump (v : SbpfVersion) : Bool := v == v1 || v == v2
def stackFrameGaps (v : SbpfVersion) : Bool := v == v0

/-! SIMD-0174 describes its arithmetic changes as "v2 or higher".
Firedancer's `fd_sbpf_enable_pqr_enabled` and the sbpf crate's `enable_pqr` select
v2 only: SIMD-0377 reuses that opcode space for JMP32 in v3. -/
def enablePqr (v : SbpfVersion) : Bool := v == v2
def explicitSignExtensionOfResults (v : SbpfVersion) : Bool := v == v2
def swapSubRegImmOperands (v : SbpfVersion) : Bool := v == v2
def disableNeg (v : SbpfVersion) : Bool := v == v2

/-! SIMD-0173 likewise says "v2 or higher"; the loader's version predicates
select v2 for these encodings. In particular v3 `callx` uses dst, not src. -/
def callxUsesSrcReg (v : SbpfVersion) : Bool := v == v2
def disableLddw (v : SbpfVersion) : Bool := v == v2
def disableLe (v : SbpfVersion) : Bool := v == v2
def moveMemoryIxClasses (v : SbpfVersion) : Bool := v == v2

/-! SIMD-0178: v3 distinguishes a syscall hash from a PC-relative call. -/
def staticSyscalls (v : SbpfVersion) : Bool := v.geV3

/-! SIMD-0189 -/
def stricterElfHeaders (v : SbpfVersion) : Bool := v.geV3
def lowerRodataVaddr (v : SbpfVersion) : Bool := v.geV3

/-! SIMD-0377 -/
def enableJmp32 (v : SbpfVersion) : Bool := v.geV3
def callxUsesDstReg (v : SbpfVersion) : Bool := v.geV3

/-- PQR and JMP32 share opcode slots and must never both be enabled
(Firedancer: static asserts in `fd_vm_interp_jump_table.c`). -/
theorem pqr_jmp32_exclusive (v : SbpfVersion) : ¬ (v.enablePqr ∧ v.enableJmp32) := by
  cases v <;> decide

/-- Every version that swaps the operands of `sub imm` also zero-extends
32-bit results (Firedancer has one `0x14`/`0x14depr` pair for both);
`aluEval`'s 32-bit `sub` relies on it. -/
theorem swapSub_eq_explicitSignExtension (v : SbpfVersion) :
    v.swapSubRegImmOperands = v.explicitSignExtensionOfResults := by
  cases v <;> rfl

end SbpfVersion
end Svm
