import Svm.Spec.Sbpf.Instr

/-!
# Opcode decoding

Models: Firedancer `src/flamenco/vm/fd_vm_interp_jump_table.c` (`V0_BASE` +
`VERSION_OVERRIDES`).  An opcode that maps to `sigill` there decodes to
`none` here.
Agave: `anza-xyz/sbpf` `src/interpreter.rs` (the `match insn.opc`).
-/

namespace Svm

def decode (v : SbpfVersion) (r : RawInstr) : Option Instr :=
  let d := r.dst
  let s := r.src
  let o := r.off
  let i := r.imm
  let R := Operand.reg s
  let I := Operand.imm i
  let mm := v.moveMemoryIxClasses
  let pqr := v.enablePqr
  let j32 := v.enableJmp32
  let on (c : Bool) (x : Instr) : Option Instr := if c then some x else none
  -- Slots shared between JMP32 (v3+) and PQR (v2).
  -- SIMD-0174 / SIMD-0377: the same byte denotes PQR in v2 and JMP32 in v3.
  let shared (c : Cond) (src : Operand) (q : Instr) : Option Instr :=
    if j32 then some (.jmp .w32 c d src o) else if pqr then some q else none
  match r.opc.toNat with
  | 0x04 => some (.alu .w32 .add d I)
  | 0x05 => some (.ja o)
  | 0x07 => some (.alu .w64 .add d I)
  | 0x0c => some (.alu .w32 .add d R)
  | 0x0f => some (.alu .w64 .add d R)
  | 0x14 => some (.alu .w32 .sub d I)
  | 0x15 => some (.jmp .w64 .eq d I o)
  | 0x16 => on j32 (.jmp .w32 .eq d I o)
  | 0x17 => some (.alu .w64 .sub d I)
  | 0x18 => on (!v.disableLddw) (.lddw d i)
  | 0x1c => some (.alu .w32 .sub d R)
  | 0x1d => some (.jmp .w64 .eq d R o)
  | 0x1e => on j32 (.jmp .w32 .eq d R o)
  | 0x1f => some (.alu .w64 .sub d R)
  | 0x24 => on (!pqr) (.alu .w32 .mul d I)
  | 0x25 => some (.jmp .w64 .gt d I o)
  | 0x26 => on j32 (.jmp .w32 .gt d I o)
  | 0x27 => some (if mm then .store .b d o I else .alu .w64 .mul d I)
  | 0x2c => some (if mm then .load .b d s o else .alu .w32 .mul d R)
  | 0x2d => some (.jmp .w64 .gt d R o)
  | 0x2e => on j32 (.jmp .w32 .gt d R o)
  | 0x2f => some (if mm then .store .b d o R else .alu .w64 .mul d R)
  | 0x34 => on (!pqr) (.alu .w32 .div d I)
  | 0x35 => some (.jmp .w64 .ge d I o)
  | 0x36 => shared .ge I (.pqr .w64 .uhmul d I)
  | 0x37 => some (if mm then .store .h d o I else .alu .w64 .div d I)
  | 0x3c => some (if mm then .load .h d s o else .alu .w32 .div d R)
  | 0x3d => some (.jmp .w64 .ge d R o)
  | 0x3e => shared .ge R (.pqr .w64 .uhmul d R)
  | 0x3f => some (if mm then .store .h d o R else .alu .w64 .div d R)
  | 0x44 => some (.alu .w32 .or d I)
  | 0x45 => some (.jmp .w64 .set d I o)
  | 0x46 => shared .set I (.pqr .w32 .udiv d I)
  | 0x47 => some (.alu .w64 .or d I)
  | 0x4c => some (.alu .w32 .or d R)
  | 0x4d => some (.jmp .w64 .set d R o)
  | 0x4e => shared .set R (.pqr .w32 .udiv d R)
  | 0x4f => some (.alu .w64 .or d R)
  | 0x54 => some (.alu .w32 .and d I)
  | 0x55 => some (.jmp .w64 .ne d I o)
  | 0x56 => shared .ne I (.pqr .w64 .udiv d I)
  | 0x57 => some (.alu .w64 .and d I)
  | 0x5c => some (.alu .w32 .and d R)
  | 0x5d => some (.jmp .w64 .ne d R o)
  | 0x5e => shared .ne R (.pqr .w64 .udiv d R)
  | 0x5f => some (.alu .w64 .and d R)
  | 0x61 => on (!mm) (.load .w d s o)
  | 0x62 => on (!mm) (.store .w d o I)
  | 0x63 => on (!mm) (.store .w d o R)
  | 0x64 => some (.alu .w32 .lsh d I)
  | 0x65 => some (.jmp .w64 .sgt d I o)
  | 0x66 => shared .sgt I (.pqr .w32 .urem d I)
  | 0x67 => some (.alu .w64 .lsh d I)
  | 0x69 => on (!mm) (.load .h d s o)
  | 0x6a => on (!mm) (.store .h d o I)
  | 0x6b => on (!mm) (.store .h d o R)
  | 0x6c => some (.alu .w32 .lsh d R)
  | 0x6d => some (.jmp .w64 .sgt d R o)
  | 0x6e => shared .sgt R (.pqr .w32 .urem d R)
  | 0x6f => some (.alu .w64 .lsh d R)
  | 0x71 => on (!mm) (.load .b d s o)
  | 0x72 => on (!mm) (.store .b d o I)
  | 0x73 => on (!mm) (.store .b d o R)
  | 0x74 => some (.alu .w32 .rsh d I)
  | 0x75 => some (.jmp .w64 .sge d I o)
  | 0x76 => shared .sge I (.pqr .w64 .urem d I)
  | 0x77 => some (.alu .w64 .rsh d I)
  | 0x79 => on (!mm) (.load .q d s o)
  | 0x7a => on (!mm) (.store .q d o I)
  | 0x7b => on (!mm) (.store .q d o R)
  | 0x7c => some (.alu .w32 .rsh d R)
  | 0x7d => some (.jmp .w64 .sge d R o)
  | 0x7e => shared .sge R (.pqr .w64 .urem d R)
  | 0x7f => some (.alu .w64 .rsh d R)
  | 0x84 => on (!v.disableNeg) (.neg .w32 d)
  | 0x85 => some (.call s i)
  | 0x86 => on pqr (.pqr .w32 .lmul d I)
  | 0x87 => some (if mm then .store .w d o I else .neg .w64 d)
  | 0x8c => on mm (.load .w d s o)
  | 0x8d => some (.callx d s i)
  | 0x8e => on pqr (.pqr .w32 .lmul d R)
  | 0x8f => on mm (.store .w d o R)
  | 0x94 => on (!pqr) (.alu .w32 .mod d I)
  | 0x95 => some .exit
  | 0x96 => on pqr (.pqr .w64 .lmul d I)
  | 0x97 => some (if mm then .store .q d o I else .alu .w64 .mod d I)
  | 0x9c => some (if mm then .load .q d s o else .alu .w32 .mod d R)
  | 0x9e => on pqr (.pqr .w64 .lmul d R)
  | 0x9f => some (if mm then .store .q d o R else .alu .w64 .mod d R)
  | 0xa4 => some (.alu .w32 .xor d I)
  | 0xa5 => some (.jmp .w64 .lt d I o)
  | 0xa6 => on j32 (.jmp .w32 .lt d I o)
  | 0xa7 => some (.alu .w64 .xor d I)
  | 0xac => some (.alu .w32 .xor d R)
  | 0xad => some (.jmp .w64 .lt d R o)
  | 0xae => on j32 (.jmp .w32 .lt d R o)
  | 0xaf => some (.alu .w64 .xor d R)
  | 0xb4 => some (.alu .w32 .mov d I)
  | 0xb5 => some (.jmp .w64 .le d I o)
  | 0xb6 => shared .le I (.pqr .w64 .shmul d I)
  | 0xb7 => some (.alu .w64 .mov d I)
  | 0xbc => some (.alu .w32 .mov d R)
  | 0xbd => some (.jmp .w64 .le d R o)
  | 0xbe => shared .le R (.pqr .w64 .shmul d R)
  | 0xbf => some (.alu .w64 .mov d R)
  | 0xc4 => some (.alu .w32 .arsh d I)
  | 0xc5 => some (.jmp .w64 .slt d I o)
  | 0xc6 => shared .slt I (.pqr .w32 .sdiv d I)
  | 0xc7 => some (.alu .w64 .arsh d I)
  | 0xcc => some (.alu .w32 .arsh d R)
  | 0xcd => some (.jmp .w64 .slt d R o)
  | 0xce => shared .slt R (.pqr .w32 .sdiv d R)
  | 0xcf => some (.alu .w64 .arsh d R)
  | 0xd4 => on (!v.disableLe) (.endian false d i)
  | 0xd5 => some (.jmp .w64 .sle d I o)
  | 0xd6 => shared .sle I (.pqr .w64 .sdiv d I)
  | 0xdc => some (.endian true d i)
  | 0xdd => some (.jmp .w64 .sle d R o)
  | 0xde => shared .sle R (.pqr .w64 .sdiv d R)
  | 0xe6 => on pqr (.pqr .w32 .srem d I)
  | 0xee => on pqr (.pqr .w32 .srem d R)
  | 0xf6 => on pqr (.pqr .w64 .srem d I)
  | 0xf7 => on v.disableLddw (.hor64 d i)
  | 0xfe => on pqr (.pqr .w64 .srem d R)
  | _ => none

end Svm
