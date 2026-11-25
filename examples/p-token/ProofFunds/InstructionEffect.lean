import ProofFunds.Conservation
import ProofFunds.OutputSize

/-! The authorized effects of the six funds instructions on the VM input buffer. -/
namespace Svm.Examples.PToken.Any
open Svm.Examples.Elf.PToken

inductive FundsInstruction where
  | transfer | transferChecked | mintTo | mintToChecked | burn | burnChecked

namespace FundsInstruction

def tag : FundsInstruction → U64
  | .transfer => 3 | .transferChecked => 12
  | .mintTo => 7 | .mintToChecked => 14
  | .burn => 8 | .burnChecked => 15

/-- Authority and exact changes to the participating records. The argument
`amount` comes from the submitted instruction data at the executor boundary. -/
def effect (op : FundsInstruction) (b out : ByteArray) (amount : U64) : Prop :=
  match op with
  | .transfer => Transfer.Authorized b ∧ ExactTransfer b out (Transfer.source b) (Transfer.destination b) amount
  | .transferChecked => TransferChecked.Authorized b ∧
      ExactTransfer b out (TransferChecked.source b) (TransferChecked.destination b) amount
  | .mintTo => MintTo.Authorized b ∧ ExactMint b out (MintTo.mint b) (MintTo.destination b) amount
  | .mintToChecked => MintToChecked.Authorized b ∧
      ExactMint b out (MintToChecked.mint b) (MintToChecked.destination b) amount
  | .burn => Burn.Authorized b ∧ ExactBurn b out (Burn.source b) (Burn.mint b) amount
  | .burnChecked => BurnChecked.Authorized b ∧
      ExactBurn b out (BurnChecked.source b) (BurnChecked.mint b) amount

/-- The complete output of the binary-derived handler, including every
account header, payload byte, delegated allowance and trailing signer. -/
noncomputable def model : FundsInstruction → ByteArray → Effect
  | .transfer => Any.transfer
  | .transferChecked => Any.transferChecked
  | .mintTo => mintToAfterWalk
  | .mintToChecked => mintToCheckedAfterWalk
  | .burn => burnAfterWalk
  | .burnChecked => burnCheckedAfterWalk

noncomputable def output (op : FundsInstruction) (b : ByteArray) := (op.model b).output

/-- Use a fact about the handler's complete successful output on its actual
VM run. Keeping the postcondition abstract avoids expanding the models. -/
theorem of_model (op : FundsInstruction) {Q : ByteArray → ByteArray → Prop} :
    (∀ b, (Abi.WellFormed b ∧ tagOf b = op.tag) → (op.model b).result = 0 → Q b (op.model b).output) →
      OnSuccess prog (fun b => Abi.WellFormed b ∧ tagOf b = op.tag) Q := by
  cases op with
  | transfer => exact Transfer.onSuccess
  | transferChecked => exact TransferChecked.onSuccess
  | mintTo => exact MintTo.onSuccess
  | mintToChecked => exact MintToChecked.onSuccess
  | burn => exact Burn.onSuccess
  | burnChecked => exact BurnChecked.onSuccess

theorem output_exact (op : FundsInstruction) :
    OnSuccess prog (fun b => Abi.WellFormed b ∧ tagOf b = op.tag) (fun b out => out = op.output b) :=
  op.of_model fun _ _ _ => rfl

private theorem onSuccess_and {p : Program} {valid : ByteArray → Prop} {q r : ByteArray → ByteArray → Prop}
    (left : OnSuccess p valid q) (right : OnSuccess p valid r) :
    OnSuccess p valid fun b out => q b out ∧ r b out :=
  fun E m n last env entry call ran ok =>
    ⟨left E m n last env entry call ran ok, right E m n last env entry call ran ok⟩

theorem onSuccess (op : FundsInstruction) :
    OnSuccess prog (fun b => Abi.WellFormed b ∧ tagOf b = op.tag) (fun b out =>
      op.effect b out (fieldAt b (Abi.instrOffset b + 1) 8) ∧ out.size = b.size) := by
  cases op with
  | transfer => exact onSuccess_and Transfer.exactAmounts Transfer.output_size
  | transferChecked => exact onSuccess_and TransferChecked.exactAmounts TransferChecked.output_size
  | mintTo => exact onSuccess_and MintTo.exactAmounts MintTo.output_size
  | mintToChecked => exact onSuccess_and MintToChecked.exactAmounts MintToChecked.output_size
  | burn => exact onSuccess_and Burn.exactAmounts Burn.output_size
  | burnChecked => exact onSuccess_and BurnChecked.exactAmounts BurnChecked.output_size

end FundsInstruction
end Svm.Examples.PToken.Any
