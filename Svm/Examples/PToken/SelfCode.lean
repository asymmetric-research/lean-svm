import Svm.Examples.PToken.OwnerCode

/-! Loaded sBPF code for the three-argument self-transfer path. The two
references resolve to the same transaction account through a stack table. -/
namespace Svm.Examples.PToken.SelfCode

def table : CodeBlock :=
  ⟨344, #[0x10bf, 0x800000007, 0x1779, 0x6b0715, 0xf7e80a7b, 0x581279, 0x210f, 0x286f00000107,
    0xfffffff800000157, 0x100080715, 0x20cb70755]⟩

def countCase : CodeBlock :=
  ⟨3610, #[0xa2bf, 0xfffff7e800000207, 0x73bf, 0x6005807a5]⟩

def three : CodeBlock :=
  ⟨3702, #[0x2008303d5, 0x300890315]⟩

def secondArg : CodeBlock :=
  ⟨3841, #[0x1371, 0xff07330355]⟩

def copyRef : CodeBlock :=
  ⟨5686, #[0x300000367, 0xa4bf, 0xfffff7e800000407, 0x340f, 0x4379, 0x8327b, 0x800000107, 0x1371,
    0xfff8cb0315]⟩

def thirdArg : CodeBlock :=
  ⟨3850, #[0x10127b, 0xf25a0005]⟩

def instruction : CodeBlock :=
  ⟨358, #[0x501279, 0x210f, 0x286700000107, 0xfffffff800000157, 0x4bf, 0x10bf, 0x979, 0x5b0915, 0x80571,
    0xff005c0515, 0xffffffff00000907, 0x8bf, 0x900000807, 0xb0d170565, 0x60d620565, 0xdaf0515,
    0x10e2d0515, 0x30e990555, 0x80f0a09a5, 0x20f0c07b5, 0x504179, 0xa512020155, 0xc44171,
    0x212000125, 0x45bf, 0x9000006b7, 0x181b0115, 0x8879, 0xf7f0a379, 0x150a351d]⟩

def funds : CodeBlock :=
  ⟨5774, #[0xf7b87a7b, 0x6b7, 0x2026f0115, 0x985179, 0xf7d81a7b, 0xeb0b813d]⟩

def authority : CodeBlock :=
  ⟨415, #[0xa7bf, 0xfffff80000000707, 0xf7f8a079, 0x80179, 0x54bf, 0xa04271, 0x10e740255]⟩

def owner : CodeBlock :=
  ⟨4122, #[0x4000009b7, 0x784279, 0xfedb125d, 0x100179, 0x804279, 0xfed8125d, 0x6b7, 0x180179, 0x884279,
    0xfeac125d, 0x200179, 0x904279, 0xfea9125d, 0x500179, 0x16303660155]⟩

def signature : CodeBlock :=
  ⟨5007, #[0x10171, 0x7040115, 0x54bf, 0x2090815, 0x208341d]⟩

def tokenOwner : CodeBlock :=
  ⟨5532, #[0x284179, 0xe1f6dd0600000218, 0x93a165d700000000, 0x1d215d, 0x304179, 0x46e1cbd900000218,
    0xac79ebce00000000, 0x19215d, 0x384179, 0xed85b41c00000218, 0x91375b5f00000000, 0x15215d,
    0x404179, 0x85f58c3a00000218, 0xa900ff7e00000000, 0x11215d, 0x283179, 0xe1f6dd0600000218,
    0x93a165d700000000, 0xd215d, 0x303179, 0x46e1cbd900000218, 0xac79ebce00000000, 0x9215d,
    0x383179, 0xed85b41c00000218, 0x91375b5f00000000, 0x5215d, 0xb7, 0x403179, 0x85f58c3a00000218,
    0xa900ff7e00000000, 0xf919211d]⟩

def exit : CodeBlock :=
  ⟨3798, #[0x95]⟩

def ranges : List CodeBlock :=
  [OwnerCode.entry, OwnerCode.headers, table, countCase, three, secondArg, copyRef, thirdArg,
    instruction, funds, authority, owner, signature, tokenOwner, exit]

def Matches (p : Program) : Prop :=
  p.version = .v0 ∧ p.entryPc = 225 ∧ ranges.all (fun b => decide (b.Matches p)) = true

instance (p : Program) : Decidable (Matches p) := by unfold Matches; infer_instance

theorem Matches.block {p : Program} (h : Matches p) (b : CodeBlock) (member : b ∈ ranges := by decide) : b.Matches p :=
  of_decide_eq_true (List.all_eq_true.mp h.2.2 b member)

end Svm.Examples.PToken.SelfCode
