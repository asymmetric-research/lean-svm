import Svm.Spec.Sbpf.Memory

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

private def distributedOffset := 72
private def activeOffset := 80
def byteSize := activeOffset + 1

/-- The `u128` total-points field gives the VM struct its 16-byte alignment. -/
def vmAlignment := 16
def vmByteSize := Bytes.alignUp byteSize vmAlignment

/-- Trailing account bytes are allowed; the bincode bool must be 0 or 1. -/
def valid (data : ByteArray) : Bool :=
  data.size ≥ byteSize && (data.get! activeOffset).toNat ≤ 1

def decode (data : ByteArray) : Option EpochRewardsSysvar :=
  if valid data then some {
    distributionStartHeight := loadLE data 0 8, partitionCount := loadLE data 8 8
    parentBlockhash := data.extract 16 48, totalPoints := loadLE data 48 16
    totalRewards := loadLE data 64 8, distributedRewards := loadLE data distributedOffset 8
    active := data.get! activeOffset == 1 }
  else none

export Bytes (le)

def encode (s : EpochRewardsSysvar) : ByteArray :=
  le 8 s.distributionStartHeight ++ le 8 s.partitionCount ++ s.parentBlockhash ++
  le 16 s.totalPoints ++ le 8 s.totalRewards ++ le 8 s.distributedRewards ++
  ByteArray.mk #[if s.active then 1 else 0]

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
