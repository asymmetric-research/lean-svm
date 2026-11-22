import Svm.Spec.Codec

namespace Svm

/-- The SIMD-0118 bincode `EpochRewards` account. Amounts are mathematical naturals;
serialization writes their low 64 bits (128 for `totalPoints`). -/
structure EpochRewardsSysvar where
  distributionStartHeight : Nat
  partitionCount : Nat
  parentBlockhash : ByteArray
  totalPoints : Nat
  totalRewards : Nat
  distributedRewards : Nat
  active : Bool

namespace EpochRewardsSysvar

open Bincode Codec in
/-- bincode `EpochRewards`. -/
def codec : Codec EpochRewardsSysvar := record do
  let distributionStartHeight ← field (·.distributionStartHeight) u64
  let partitionCount ← field (·.partitionCount) u64
  let parentBlockhash ← field (·.parentBlockhash) (bytes 32)
  let totalPoints ← field (·.totalPoints) u128
  let totalRewards ← field (·.totalRewards) u64
  let distributedRewards ← field (·.distributedRewards) u64
  let active ← field (·.active) bool
  return { distributionStartHeight, partitionCount, parentBlockhash, totalPoints, totalRewards,
           distributedRewards, active }

/-- Where the two fields that change in place are: after four `u64`s, the hash
and the `u128`.  `Svm.Proof.EpochRewardsSysvar` proves that they are the
codec's `distributedRewards` and `active`. -/
private def distributedOffset := 8 + 8 + 32 + 16 + 8
private def activeOffset := distributedOffset + 8
def byteSize := activeOffset + 1

/-- The `u128` total-points field gives the VM struct its 16-byte alignment. -/
def vmAlignment := 16
def vmByteSize := Bytes.alignUp byteSize vmAlignment

/-- Trailing account bytes are allowed; the bincode bool must be 0 or 1. -/
def decode (data : ByteArray) : Option EpochRewardsSysvar := codec.decode data

def encode (s : EpochRewardsSysvar) : ByteArray := codec.enc s

/-- The VM getter returns the bincode fields followed by the struct's tail padding. -/
def encodeVm (s : EpochRewardsSysvar) : ByteArray :=
  s.encode ++ Bytes.zeros (vmByteSize - byteSize)

/-- Partition writes change only the indicated field in the bincode prefix.
In particular, they preserve the stored points and drop any trailing bytes. -/
def writeDistributed (data : ByteArray) (amount : Nat) : ByteArray :=
  storeLE (data.extract 0 byteSize) distributedOffset amount 8

def deactivate (data : ByteArray) : ByteArray :=
  (data.extract 0 byteSize).set! activeOffset 0

end EpochRewardsSysvar
end Svm
