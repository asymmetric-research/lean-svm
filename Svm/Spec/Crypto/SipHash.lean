import Svm.Spec.Sbpf.Memory

/-! SipHash-1-3 (`fd_siphash13`): one SipRound per message word, three to finalize. -/
namespace Svm.Crypto.SipHash

private structure State where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64

/-- The four SipHash IV words, XORed with the two halves of the key. -/
private def initialState (key0 key1 : UInt64) : State :=
  ⟨0x736f6d6570736575 ^^^ key0, 0x646f72616e646f6d ^^^ key1,
   0x6c7967656e657261 ^^^ key0, 0x7465646279746573 ^^^ key1⟩

private def rotate (word bits : UInt64) := (word <<< bits) ||| (word >>> (64 - bits))

private def round (state : State) : State :=
  let v0 := state.v0 + state.v1
  let v1 := rotate state.v1 13 ^^^ v0
  let v2 := state.v2 + state.v3
  let v3 := rotate state.v3 16 ^^^ v2
  let v0 := rotate v0 32 + v3
  let v3 := rotate v3 21 ^^^ v0
  let v2 := v2 + v1
  ⟨v0, rotate v1 17 ^^^ v2, rotate v2 32, v3⟩

private def compress (state : State) (word : UInt64) : State :=
  let mixed := round { state with v3 := state.v3 ^^^ word }
  { mixed with v0 := mixed.v0 ^^^ word }

/-- Hash a `size`-byte prefix of `data` (the whole buffer by default). The final word
holds the remaining little-endian bytes and the low length byte in its high octet. -/
def hash13 (key0 key1 : UInt64) (data : ByteArray) (size : Nat := data.size) : UInt64 := Id.run do
  let mut state := initialState key0 key1
  for index in [:size / 8] do
    state := compress state (loadLE64 data (8 * index) 8)
  let tail := loadLE64 data (8 * (size / 8)) (size % 8)
  state := compress state (tail ||| (UInt64.ofNat size <<< 56))
  -- The 0xff tag distinguishes finalization from another message round.
  state := { state with v2 := state.v2 ^^^ 0xff }
  for _ in [:3] do state := round state
  return state.v0 ^^^ state.v1 ^^^ state.v2 ^^^ state.v3

end Svm.Crypto.SipHash
