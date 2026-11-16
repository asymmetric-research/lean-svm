import Svm.Spec.Crypto.Blake3
import Svm.Spec.Runtime.Context

/-!
# Accounts lattice hash

Models: Firedancer `src/ballet/lthash/fd_lthash.h`,
`fd_hashes_account_lthash_simple` (`src/flamenco/runtime/fd_hashes.c`).
Agave: `lattice-hash`, `accounts-db/src/accounts_hash.rs`
(`AccountLtHash`).  SIMD-0215.

The hash of the account state is the sum, in the group of 1024 `u16`
lanes, of one 2048-byte BLAKE3 output per account.  It is homomorphic:
changing an account subtracts its old hash and adds the new one, in any
order.
-/

namespace Svm.LtHash

/-- Size of a lattice hash in bytes: 1024 lanes of 16 bits. -/
def size : Nat := 2048

/-- The hash of the empty account set; also the hash of an account without
lamports, which does not exist. -/
def zero : ByteArray := ByteArray.mk (Array.replicate size 0)

/-- Lane-wise combination of two hashes. -/
def lanes (f : Nat → Nat → Nat) (a b : ByteArray) : ByteArray :=
  (List.range (size / 2)).foldl (init := ByteArray.empty) fun acc i =>
    let x := f ((a.get! (2 * i)).toNat + 256 * (a.get! (2 * i + 1)).toNat)
               ((b.get! (2 * i)).toNat + 256 * (b.get! (2 * i + 1)).toNat) % 65536
    (acc.push (UInt8.ofNat (x % 256))).push (UInt8.ofNat (x / 256))

def add (a b : ByteArray) : ByteArray := lanes (· + ·) a b
def sub (a b : ByteArray) : ByteArray := lanes (fun x y => x + 65536 - y) a b

/-- Firedancer `fd_hashes_account_lthash_simple`. -/
def ofAccount (key : Pubkey) (a : Account) : ByteArray :=
  if a.lamports = 0 then zero
  else
    let lamports := (List.range 8).foldl (init := ByteArray.empty) fun acc i =>
      acc.push (UInt8.ofNat (a.lamports / 256 ^ i % 256))
    Crypto.Blake3.hashXof
      (lamports ++ a.data ++ ByteArray.mk #[if a.executable then 1 else 0] ++ a.owner.bytes ++ key.bytes)
      size

/-- The hash after an account changed from `old` to `new`. -/
def update (h : ByteArray) (key : Pubkey) (old new : Account) : ByteArray :=
  add (sub h (ofAccount key old)) (ofAccount key new)

end Svm.LtHash
