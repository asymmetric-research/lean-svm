import Svm.Spec.Crypto.Keccak256

/-! Merlin transcripts, using the STROBE-128 operations used by Solana's
ZK SDK (`ballet/merlin/fd_merlin.c`). Lengths are framed as little-endian u32. -/
namespace Svm.Crypto

structure Merlin where
  lanes : Array UInt64
  pos : Nat := 0
  beginPos : Nat := 0

namespace Merlin

def leBytes (width value : Nat) : ByteArray :=
  ⟨(Array.range width).map fun i => UInt8.ofNat (value >>> (8*i))⟩

private def xorByte (s : Merlin) (i : Nat) (v : UInt8) : Merlin :=
  {s with lanes := s.lanes.modify (i / 8) (· ^^^ (v.toUInt64 <<< (8 * (i % 8)).toUInt64))}

private def permute (s : Merlin) : Merlin :=
  let padded := ((s.xorByte s.pos s.beginPos.toUInt8).xorByte (s.pos+1) 4).xorByte 167 128
  {lanes := Keccak256.permute padded.lanes}

private def advance (s : Merlin) : Merlin :=
  let s := {s with pos := s.pos + 1}
  if s.pos == 166 then s.permute else s

private def absorb (s : Merlin) (b : ByteArray) : Merlin :=
  b.foldl (fun st v => (st.xorByte st.pos v).advance) s

private def beginOp (s : Merlin) (flags : UInt8) : Merlin :=
  let st := {s with beginPos := s.pos+1}
  let st := st.absorb ⟨#[s.beginPos.toUInt8, flags]⟩
  if flags &&& 4 != 0 && st.pos != 0 then st.permute else st

private def framed (s : Merlin) (label : String) (length : Nat) : Merlin :=
  ((s.beginOp 18).absorb label.toUTF8).absorb (leBytes 4 length)

def append (s : Merlin) (label : String) (msg : ByteArray) : Merlin :=
  (((s.framed label msg.size).beginOp 2).absorb msg)

def domain (s : Merlin) (name : String) := s.append "dom-sep" name.toUTF8

def init (label : String) : Merlin :=
  let header := ByteArray.mk #[1,168,1,0,1,96] ++ "STROBEv1.0.2".toUTF8
  let seed := ({lanes := Array.replicate 25 0} : Merlin).absorb header
  let st : Merlin := {lanes := Keccak256.permute seed.lanes}
  ((st.beginOp 18).absorb "Merlin v1.0".toUTF8).domain label

/-- Squeezing also erases the bytes returned; later challenges depend on every squeeze. -/
def challenge (s : Merlin) (label : String) (length : Nat) : ByteArray × Merlin := Id.run do
  let mut st := (s.framed label length).beginOp 7
  let mut bytes := ByteArray.empty
  for _ in [:length] do
    let v := (st.lanes[st.pos / 8]! >>> (8 * (st.pos % 8)).toUInt64).toUInt8
    bytes := bytes.push v
    st := (st.xorByte st.pos v).advance
  return (bytes, st)

end Merlin
end Svm.Crypto
