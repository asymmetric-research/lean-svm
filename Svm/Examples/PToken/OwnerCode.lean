import Svm.Proof.Path
import Svm.Examples.PToken.TransferExit

/-! Raw instruction ranges used by the three-account owner transfer. Each
range is matched against the loaded text, and path proofs decode those words. -/
namespace Svm.Examples.PToken.OwnerCode

def entry : CodeBlock :=
  ⟨225, #[0x1271, 0x3006d0215]⟩

def headers : CodeBlock :=
  ⟨336, #[0x581279, 0xa500060255, 0x29101271, 0xff00040255, 0x29601279,
    0xa500020255, 0x52181271, 0xff0f610215]⟩

def parse : CodeBlock :=
  ⟨4281, #[0x52681479, 0x43bf, 0x700000307, 0xfffffff800000357, 0x12bf,
    0x320f, 0x7a782379, 0x9f09703a5, 0x7a802371, 0x3f0950355,
    0x3000006b7, 0x7b7]⟩

def states : CodeBlock :=
  ⟨4293, #[0xcc1371, 0x2030f0325, 0x4970315, 0x29d41571, 0x2030c0525,
    0x4940515, 0x6b7, 0x11000007b7, 0x203080315, 0x203070515]⟩

def funds : CodeBlock :=
  ⟨4303, #[0x7a812279, 0x1000007b7, 0xa01379, 0x30323ad]⟩

def mint : CodeBlock :=
  ⟨4307, #[0x29681579, 0x601079, 0x2ff505d, 0x29701579, 0x681079,
    0x2fc505d, 0x29781579, 0x701079, 0x2f9505d, 0x29801579,
    0x781079, 0x2f6505d]⟩

def delegate : CodeBlock :=
  ⟨4319, #[0x52201579, 0xa81071, 0x101ce0055]⟩

def owner : CodeBlock :=
  ⟨4784, #[0x4000007b7, 0x801079, 0x123505d, 0x52281579, 0x881079,
    0x120505d, 0x52301579, 0x901079, 0x11d505d, 0x52381579,
    0x981079, 0x11a505d, 0x163017f0455]⟩

def signature : CodeBlock :=
  ⟨5180, #[0x52191471, 0x3d10415, 0x1c70215]⟩

def zeroSource : CodeBlock :=
  ⟨5638, #[0x6000006b7, 0x301279, 0xe1f6dd0600000318, 0x93a165d700000000, 0x205325d,
    0x381279, 0x46e1cbd900000318, 0xac79ebce00000000, 0x201325d, 0x401279,
    0xed85b41c00000318, 0x91375b5f00000000, 0x1fd325d, 0x481279, 0x85f58c3a00000318,
    0xa900ff7e00000000, 0x1f9325d]⟩

def zeroDest : CodeBlock :=
  ⟨5655, #[0x29381279, 0xe1f6dd0600000318, 0x93a165d700000000, 0x1f5325d, 0x29401279,
    0x46e1cbd900000318, 0xac79ebce00000000, 0x1f1325d, 0x29481279, 0xed85b41c00000318,
    0x91375b5f00000000, 0x1ed325d, 0xb7, 0x29501179, 0x85f58c3a00000218,
    0xa900ff7e00000000, 0xf8ae211d]⟩

def ranges : List CodeBlock :=
  [entry, headers, parse, states, funds, mint, delegate, owner, signature, zeroSource, zeroDest]

/-- Finite, executable code identity used by the VM proofs and by the artifact check. -/
def Matches (p : Program) : Prop :=
  p.version = .v0 ∧ p.entryPc = 225 ∧ HasTransferBlock p ∧ HasTransferReturn p ∧
  ranges.all (fun b => decide (b.Matches p)) = true

instance (p : Program) : Decidable (Matches p) := by
  unfold Matches HasTransferBlock HasTransferReturn
  infer_instance

namespace Matches
theorem version {p : Program} (h : Matches p) : p.version = .v0 := h.1
theorem entryPc {p : Program} (h : Matches p) : p.entryPc = 225 := h.2.1
theorem transfer {p : Program} (h : Matches p) : HasTransferBlock p := h.2.2.1
theorem returnCode {p : Program} (h : Matches p) : HasTransferReturn p := h.2.2.2.1
theorem block {p : Program} (h : Matches p) (b : CodeBlock) (member : b ∈ ranges := by decide) : b.Matches p :=
  of_decide_eq_true (List.all_eq_true.mp h.2.2.2.2 b member)
end Matches

end Svm.Examples.PToken.OwnerCode
