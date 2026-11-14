import Svm.Spec.Sbpf.Vm

/-!
# Static verifier

Models: Firedancer `fd_vm_validate` (`src/flamenco/vm/fd_vm.c`).
Agave: `anza-xyz/sbpf` `src/verifier.rs` (`RequisiteVerifier`).

Firedancer drives its checks from a per-opcode `validation_map`; here the
same checks are stated on the decoded instruction.  An opcode is valid in
the map exactly when `decode` succeeds.

Only acceptance vs. rejection is consensus-relevant; the error constructor
is for diagnostics.
-/

namespace Svm

inductive VerifyError where
  | empty
  | invalidOpcode
  | jumpOutOfBounds
  | jumpToLddwTail
  | invalidEndianWidth
  | incompleteLddw
  | lddwNoTail
  | divideByZeroImm
  | shiftOverflow
  | invalidCallxReg
  | invalidSrcReg
  | invalidDstReg
  deriving DecidableEq, Repr

/-- Opcode byte of the instruction word at index `i` (0 if out of range). -/
def Program.opcodeAt (p : Program) (i : Nat) : Nat :=
  ((p.text[i]?.getD 0).extractLsb' 0 8).toNat

/-- Checks for the instruction at index `i`.  Returns the number of extra
words to skip (1 for `lddw`). -/
def verifyInstr (p : Program) (i : Nat) (w : U64) : Except VerifyError Nat := do
  let v := p.version
  let r := RawInstr.ofWord w
  let some ins := decode v r | throw .invalidOpcode
  let checkJump (off : U16) : Except VerifyError Unit := do
    let target : Int := (i : Int) + off.toInt + 1
    if target < 0 ∨ target ≥ (p.text.size : Int) then throw .jumpOutOfBounds
    if p.opcodeAt target.toNat = 0 then throw .jumpToLddwTail
  let skip : Nat ←
    match ins with
    | .ja off => do checkJump off; pure 0
    | .jmp _ _ _ _ off => do checkJump off; pure 0
    | .endian _ _ bits =>
      if bits.toNat = 16 ∨ bits.toNat = 32 ∨ bits.toNat = 64 then pure 0
      else throw .invalidEndianWidth
    | .lddw _ _ =>
      if i + 1 ≥ p.text.size then throw .incompleteLddw
      else if p.opcodeAt (i + 1) ≠ 0 then throw .lddwNoTail
      else pure 1
    | .alu w op _ (.imm x) =>
      match op with
      | .div | .mod => if x = 0 then throw .divideByZeroImm else pure 0
      | .lsh | .rsh | .arsh =>
        let bits := match w with | .w32 => 32 | .w64 => 64
        if x.toNat ≥ bits then throw .shiftOverflow else pure 0
      | _ => pure 0
    | .pqr _ op _ (.imm x) =>
      match op with
      | .udiv | .urem | .sdiv | .srem => if x = 0 then throw .divideByZeroImm else pure 0
      | _ => pure 0
    | .callx d s imm =>
      let n := if v.callxUsesSrcReg then s.val
               else if v.callxUsesDstReg then d.val
               else imm.toNat
      if n > 9 then throw .invalidCallxReg else pure 0
    | _ => pure 0
  -- Register checks apply to the raw fields of every instruction.
  if r.src.val > 10 then throw .invalidSrcReg
  -- SIMD-0166: `add64 r10, imm` adjusts the stack pointer manually.
  if r.dst.val = 10 ∧ v.manualStackFrameBump ∧ r.opc.toNat = 0x07 ∧ r.imm.toNat % 64 = 0 then
    return skip
  let isStore := match ins with | .store .. => true | _ => false
  if r.dst.val = 10 ∧ !isStore then throw .invalidDstReg
  if r.dst.val > 10 then throw .invalidDstReg
  return skip

def verifyFrom (p : Program) (i : Nat) : Except VerifyError Unit :=
  if h : i < p.text.size then
    match verifyInstr p i p.text[i] with
    | .error e => .error e
    | .ok skip => verifyFrom p (i + 1 + skip)
  else .ok ()
termination_by p.text.size - i

def verify (p : Program) : Except VerifyError Unit :=
  if p.text.size = 0 then .error .empty else verifyFrom p 0

end Svm
