import Svm.Harness.VmDiff
import Svm.Spec.Program.ZkElGamal
import Svm.Test.Basic

/-! Small, standalone known-answer tests from the pinned `test_merlin.c`
and `test_fd_zksdk_pubkey_validity.h`. Exercise a context account from
creation to close, as well as the rejection paths on either side of charging. -/
open Svm Svm.Harness.VmDiff

namespace Svm.Test.ZkElGamal

private def hex (s : String) : IO ByteArray := do
  let some b := hexBytes? s | throw (IO.userError "invalid test vector")
  return b

private def key (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, rfl⟩

/-- `[L]G + [L]H = 0` in Ristretto. Share digits between different
points, exercise bit 252, and cross the 31/32-term schedule boundary. -/
private def checkMultiscalar : IO Unit := do
  let some g := Crypto.Zk.point Crypto.Zk.G | throw (IO.userError "invalid G")
  let some h := Crypto.Zk.point Crypto.Zk.H | throw (IO.userError "invalid H")
  let last := Crypto.Ed25519.L - 1
  for count in [31, 32] do
    let terms := #[(1, g), (1, h), (last, g), (last, h)] ++ Array.replicate (count - 4) (0, g)
    unless Crypto.Zk.vanishes terms && !Crypto.Zk.vanishes (terms.set! 0 (0, g)) do
      throw (IO.userError s!"incorrect Ristretto identity test for {count} terms")

/-- One independent, accepted proof per opcode, paired with a changed
response. This also catches accidentally treating a well-formed proof as a valid one. -/
private def checkProofVectors : IO Unit := do
  let mut seen := #[]
  for line in ← IO.FS.lines (← dataFile "zk_vectors.txt") do
    if line.startsWith "#" then continue
    let [name,bytes] := line.splitOn " " | throw (IO.userError "invalid ZK vector row")
    let data ← hex bytes
    let tag := data.get! 0
    let some op := ZkElGamal.decode tag | throw (IO.userError s!"unknown opcode in {name}")
    let off := 1+op.layout.contextBytes
    let ctx := data.extract 1 off
    let pf := data.extract off data.size
    unless op.verify ctx pf do throw (IO.userError s!"rejected pinned proof: {name}")
    let i := pf.size-32
    if op.verify ctx (pf.set! i (pf.get! i ^^^ 1)) then
      throw (IO.userError s!"accepted modified response: {name}")
    seen := seen.push tag.toNat
  unless seen == (Array.range 12).map (·+1) do throw (IO.userError "incomplete ZK verifier coverage")

def run : IO Unit := do
  let t := (Crypto.Merlin.init "test protocol").append "some label" "some data".toUTF8
  let (c,_) := t.challenge "challenge" 32
  unless toHex c == "d5a21972d0d5fe320c0d263fac7fffb8145aa640af6e9bca177c03c7efcf0615" do
    throw (IO.userError "Merlin transcript challenge mismatch")
  checkMultiscalar
  checkProofVectors
  let pk ← hex "8e401e07ff61abd8236f4a086c1e46b9062bc0ba8e45628dce69371d9dd4a234"
  let proof ← hex ("bc7fe833f1b991b5344785ec2c6ab9f6fd984f4d1e5d0f0d2d5d6c1020449a7d" ++
    "ac16dfe1e004a1039f55419289a783793556f27d627bfc0f1f46f9364cbba20e")
  let id := Pubkey.zkElGamalProofProgram
  let payer := {emptyAccount with lamports := 11}
  let ctx := {payer with owner := id, data := SlotBank.zeros 65}
  let src := {payer with data := (SlotBank.zeros 7) ++ pk ++ proof ++ ⟨#[0xff]⟩}
  let txn : TxnCtx := { keys := #[id,key 1,key 2,key 3,key 4], accounts := #[emptyAccount,ctx,payer,payer,src] }
  let arg (idx : Nat) (write sign : Bool) : InstrAccount := ⟨idx,idx,write,sign⟩
  let verify : InstrInfo := ⟨0, #[arg 4 false false, arg 1 true false, arg 2 false false], ⟨#[4,7,0,0,0]⟩⟩
  let f := FeatureSet.ofList [.reenable_zk_elgamal_proof_program]
  let created := ZkElGamal.execute f txn verify 3000
  unless created.result == .ok () && created.cu == 400 &&
      created.txn.accounts[1]!.data == ((key 2).bytes.push 4 ++ pk) do
    throw (IO.userError s!"context creation: {repr created.result}, {created.cu} CU left")
  let closeIx : InstrInfo := ⟨0, #[arg 1 true false, arg 3 true false, arg 2 false true], ⟨#[0]⟩⟩
  let closed := ZkElGamal.execute f created.txn closeIx 3300
  let a := closed.txn.accounts[1]!
  unless closed.result == .ok () && closed.cu == 0 && a.owner == Pubkey.systemProgram &&
      a.lamports == 0 && a.data.isEmpty && closed.txn.accounts[3]!.lamports == 22 do
    throw (IO.userError s!"close context: {repr closed.result}")
  let corrupted := proof.set! 32 (proof.get! 32 ^^^ 1)
  let inlineIx := {verify with data := (ByteArray.mk #[4]) ++ pk ++ corrupted, accounts := #[]}
  for (fs,ix,cu,expected,left) in #[
      (f,inlineIx,2601,InstrError.invalidInstructionData,1),
      (f,{verify with data := ⟨#[4,9,0,0,0]⟩},2601,.invalidAccountData,1),
      (f,inlineIx,2599,.computationalBudgetExceeded,0),
      (FeatureSet.ofList [],verify,2601,.invalidInstructionData,2601),
      (f,{verify with data := ⟨#[255]⟩},2601,.invalidInstructionData,2601)] do
    let out := ZkElGamal.execute fs txn ix cu
    unless out.result == .error expected && out.cu == left do
      throw (IO.userError s!"expected {repr expected}/{left}, got {repr out.result}/{out.cu}")
  IO.println "ZK ElGamal: Merlin, all 12 proof types and changed responses, account-backed create/close and rejection metering passed"

end Svm.Test.ZkElGamal
