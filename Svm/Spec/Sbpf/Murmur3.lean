import Svm.Spec.Sbpf.Memory

/-!
# Murmur3 (32-bit)

sBPF names functions and syscalls by the Murmur3 hash of their name, and
internal call targets by the hash of their 8-byte little-endian program
counter.  Models Firedancer `fd_murmur3_32` and `fd_pchash`
(`src/ballet/murmur3`).
-/

namespace Svm

def murmur3 (data : ByteArray) (seed : UInt32 := 0) : UInt32 := Id.run do
  let c1 : UInt32 := 0xcc9e2d51
  let c2 : UInt32 := 0x1b873593
  let rotl (x : UInt32) (r : UInt32) : UInt32 := (x <<< r) ||| (x >>> (32 - r))
  let mut h := seed
  let nblocks := data.size / 4
  for i in [0:nblocks] do
    let mut k : UInt32 := (loadLE data (4 * i) 4).toUInt32
    k := rotl (k * c1) 15 * c2
    h := rotl (h ^^^ k) 13 * 5 + 0xe6546b64
  let rem := data.size % 4
  if rem > 0 then
    let mut k : UInt32 := 0
    for j in [0:rem] do
      k := k ^^^ ((data.get! (4 * nblocks + j)).toUInt32 <<< (8 * j).toUInt32)
    h := h ^^^ (rotl (k * c1) 15 * c2)
  h := h ^^^ data.size.toUInt32
  h := h ^^^ (h >>> 16)
  h := h * 0x85ebca6b
  h := h ^^^ (h >>> 13)
  h := h * 0xc2b2ae35
  h := h ^^^ (h >>> 16)
  return h

/-- Key of an internal call target: Murmur3 of the 64-bit little-endian pc
(Firedancer `fd_pchash`). -/
def pchash (pc : Nat) : UInt32 := murmur3 (Bytes.le 8 pc)

/-- Key of a syscall or named function. -/
def symbolKey (name : String) : UInt32 := murmur3 name.toUTF8

/-- Key of the function named "entrypoint", which calls to the program's
entry carry (Firedancer `FD_SBPF_ENTRYPOINT_HASH`). -/
def entrypointKey : UInt32 := symbolKey "entrypoint"

theorem entrypointKey_eq : entrypointKey = 0x71e3cf81 := by decide +kernel

end Svm
