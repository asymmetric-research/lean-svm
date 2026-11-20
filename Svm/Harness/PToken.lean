import Svm.Harness.Gap
import Svm.Exec
import Svm.Spec.Mainnet

/-! Concrete execution regressions against the pinned, unmodified ELF.
These tests are witnesses and counterexample searches, NOT universal proofs.
Failed instruction scratch state is deliberately not treated as committed state.
-/
namespace Svm.Harness.PToken

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
def key (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, rfl⟩
abbrev tokenId := Pubkey.tokenProgram

def nativeMint : Pubkey :=
  ⟨⟨#[0x06, 0x9b, 0x88, 0x57, 0xfe, 0xab, 0x81, 0x84, 0xfb, 0x68, 0x7f, 0x63, 0x46, 0x18, 0xc0, 0x35,
      0xda, 0xc4, 0x39, 0xdc, 0x1a, 0xeb, 0x3b, 0x55, 0x98, 0xa0, 0xf0, 0x00, 0x00, 0x00, 0x00, 0x01]⟩, rfl⟩

def putKey (b : ByteArray) (off : Nat) (k : Pubkey) : ByteArray :=
  (List.range 32).foldl (fun b i => b.set! (off + i) (k.bytes.get! i)) b

def tokenData (amount : Nat) (owner : Pubkey := key 4) (mint : Pubkey := key 3)
    (delegate : Option (Pubkey × Nat) := none) (frozen : Bool := false)
    (native : Option Nat := none) : ByteArray := Id.run do
  let mut b := putKey (putKey (zeros 165) 0 mint) 32 owner
  b := storeLE b 64 amount 8
  b := b.set! 108 (if frozen then 2 else 1)
  if let some (k, amount) := delegate then
    b := putKey (storeLE b 72 1 4) 76 k
    b := storeLE b 121 amount 8
  if let some reserve := native then
    b := storeLE (storeLE b 109 1 4) 113 reserve 8
  return b

def mintData (supply : Nat) : ByteArray :=
  ((storeLE (putKey (storeLE (zeros 82) 0 1 4) 4 (key 4)) 36 supply 8).set! 44 9).set! 45 1

def account (data : ByteArray) (lamports : Nat := 2039280) : Account :=
  { data, lamports, owner := tokenId, executable := false }

def amountIx (tag amount : Nat) (checked : Bool := false) : ByteArray :=
  let b := storeLE ((zeros 9).set! 0 (UInt8.ofNat tag)) 1 amount 8
  if checked then b.push 9 else b

structure Case where
  name : String
  source : Account
  destination : Account
  mint : Account
  /-- Transaction indices: program=0, source=1, destination=2, mint=3,
  authority=4. Repeated indices really alias the same runtime account. -/
  indices : Array Nat
  data : ByteArray
  signer : Bool := true
  signerIndex : Nat := 4
  authority : Pubkey := key 4
  authorityAccount : Account := { data := ByteArray.empty, lamports := 1, owner := Pubkey.zero, executable := false }
  sourceWritable : Bool := true
  cu : Nat := 200000
  expected : Except InstrError Unit := .ok ()
  /-- Exact expected data and lamports for successful runs. -/
  after : Array (Nat × Account) := #[]

def features (mode : Nat) : FeatureSet :=
  FeatureSet.ofList ((assumedActive.map Prod.fst) ++
    [.reenable_sbpf_v0_execution, .provide_instruction_data_offset_in_vm_r2, .get_sysvar_syscall_enabled] ++
    (if mode ≥ 1 then [.virtual_address_space_adjustments] else []) ++
    (if mode ≥ 2 then [.account_data_direct_mapping,
      .direct_account_pointers_in_program_input] else []))

def rentData : ByteArray :=
  (storeLE (storeLE (zeros 17) 0 3480 8) 8 0x4000000000000000 8).set! 16 50

def accountEq (a b : Account) : Bool :=
  a.lamports == b.lamports && a.data == b.data && a.owner == b.owner && a.executable == b.executable

def resultEq : Completion InstrError → Except InstrError Unit → Bool
  | .ok (), .ok () => true
  | .error a, .error b => decide (a = b)
  | _, _ => false

def runCase (elf : ByteArray) (mode : Nat) (c : Case) : Array String := Id.run do
  let program : Account := { data := elf, lamports := 1, owner := Pubkey.bpfLoader, executable := true }
  let t : TxnCtx :=
    { keys := #[tokenId, key 1, key 2, key 3, c.authority]
      accounts := #[program, c.source, c.destination, c.mint, c.authorityAccount] }
  let instr : InstrInfo :=
    { programIdx := 0, data := c.data
      accounts := c.indices.map fun i =>
        { indexInTxn := i, indexInCaller := i
          isWritable := if i == 1 then c.sourceWritable else i == 2 || i == 3
          isSigner := i == c.signerIndex && c.signer } }
  let env : ExecEnv := { features := features mode, sysvars := { rent := some rentData }, epochStakes := .unavailable, slot := 469268065 }
  let o := executeTopLevel env t instr c.cu 0
  let mut errs := #[]
  if let .gap g := o.result then return #[s!"UNMODELLED: {g}"]
  if !resultEq o.result c.expected then
    errs := errs.push s!"result {repr o.result}, expected {repr c.expected}"
  if c.expected.isOk && (o.result == .ok ()) then
    for (i, expected) in c.after do
      if !accountEq o.txn.accounts[i]! expected then
        let a := o.txn.accounts[i]!
        errs := errs.push s!"account {i}: data/owner/lamports mismatch; amount={loadLE a.data 64 8}, supply={loadLE a.data 36 8}, lamports={a.lamports}"
    -- Check every account, not just the ones expected to change.
    for i in [0:t.accounts.size] do
      if !(c.after.any (fun p => p.1 == i)) && !accountEq o.txn.accounts[i]! t.accounts[i]! then
        errs := errs.push s!"unexpected write to account {i}"
    if o.txn.instrLamports instr != t.instrLamports instr then
      errs := errs.push "instruction lamports not conserved"
  return errs

def cases : Array Case := Id.run do
  let mut cs := #[]
  let max := 2^64 - 1
  for (s, d, a) in #[(0, 0, 0), (1, 0, 1), (10, 20, 4),
      (max, 0, max), (1, max-1, 1), (max, 0, 0), (max/2, max/2, max/2)] do
    for checked in #[false, true] do
      let base : Case :=
        { name := s!"transfer/{checked}/{s}/{d}/{a}"
          source := account (tokenData s), destination := account (tokenData d (key 6))
          mint := account (mintData (s+d))
          indices := if checked then #[1,3,2,4] else #[1,2,4]
          data := amountIx (if checked then 12 else 3) a checked
          after := #[(1, account (tokenData (s-a))), (2, account (tokenData (d+a) (key 6)))] }
      cs := cs.push base
      cs := cs.push { base with
        name := base.name ++ "/no-signature", signer := false,
        expected := .error .missingRequiredSignature, after := #[] }
      cs := cs.push { base with
        name := base.name ++ "/wrong-owner", authority := key 7,
        expected := .error (.custom 4), after := #[] }
      cs := cs.push { base with
        name := base.name ++ "/self",
        indices := if checked then #[1,3,1,4] else #[1,1,4], after := #[] }
  let base : Case :=
    { name := "transfer", source := account (tokenData 10)
      destination := account (tokenData 20 (key 6)), mint := account (mintData 30)
      indices := #[1,2,4], data := amountIx 3 4 }
  -- The instruction trailer moves with the padded authority length.
  for (length, amount) in #[(7,4), (8,0), (9,4), (354,0), (356,1)] do
    cs := cs.push { base with
      name := s!"transfer/authority-data-{length}", data := amountIx 3 amount
      authorityAccount := { base.authorityAccount with data := zeros length }
      after := #[(1, account (tokenData (10-amount))), (2, account (tokenData (20+amount) (key 6)))] }
  for signerIdx in [1, 2] do
    let owner := key (UInt8.ofNat signerIdx)
    cs := cs.push { base with
      name := s!"transfer/authority-slot-{signerIdx}", indices := #[1, 2, signerIdx],
      signerIndex := signerIdx, source := account (tokenData 10 owner),
      after := #[(1, account (tokenData 6 owner)), (2, account (tokenData 24 (key 6)))] }
  cs := cs.push { base with
    name := "transfer/insufficient", data := amountIx 3 11,
    expected := .error (.custom 1) }
  cs := cs.push { base with
    name := "transfer/frozen", source := account (tokenData 10 (key 4) (key 3) none true),
    expected := .error (.custom 17) }
  cs := cs.push { base with
    name := "transfer/mint-mismatch", destination := account (tokenData 20 (key 6) (key 7)),
    expected := .error (.custom 3) }
  cs := cs.push { base with
    name := "transfer/read-only", sourceWritable := false,
    expected := .error .readonlyDataModified }
  for allowance in #[3,4,10] do
    let source := account (tokenData 10 (key 7) (key 3) (some (key 4, allowance)))
    let sourceAfter := account (tokenData 6 (key 7) (key 3)
      (if allowance == 4 then none else some (key 4, allowance - 4)))
    -- clear_delegate clears the tag but deliberately retains the key bytes.
    let sourceAfter := if allowance == 4 then
      { sourceAfter with data := putKey sourceAfter.data 76 (key 4) } else sourceAfter
    cs := cs.push { base with
      name := s!"transfer/delegate/{allowance}", source,
      expected := if allowance < 4 then .error (.custom 1) else .ok (),
      after := #[(1,sourceAfter),(2,account (tokenData 24 (key 6)))] }
  for (balance, supply, amount) in #[(0,0,0),(10,30,4),(max,max,max),(1,max,1)] do
    for checked in #[false,true] do
      let burn : Case := { base with
        name := s!"burn/{checked}/{balance}/{supply}/{amount}"
        source := account (tokenData balance), destination := account (tokenData (supply-balance) (key 6)), mint := account (mintData supply)
        indices := #[1,3,4], data := amountIx (if checked then 15 else 8) amount checked
        after := #[(1,account (tokenData (balance-amount))), (3,account (mintData (supply-amount)))] }
      cs := cs.push burn
      cs := cs.push { burn with
        name := burn.name ++ "/no-signature", signer := false,
        expected := .error .missingRequiredSignature, after := #[] }
  for (balance, supply, amount) in #[(0,0,0),(0,0,1),(10,30,4),(0,0,max),(max-1,max-1,1)] do
    for checked in #[false,true] do
      let mint : Case := { base with
        name := s!"mint/{checked}/{balance}/{supply}/{amount}"
        source := account (tokenData (supply-balance)), destination := account (tokenData balance (key 6)), mint := account (mintData supply)
        indices := #[3,2,4], data := amountIx (if checked then 14 else 7) amount checked
        after := #[(2,account (tokenData (balance+amount) (key 6))), (3,account (mintData (supply+amount)))] }
      cs := cs.push mint
      cs := cs.push { mint with
        name := mint.name ++ "/no-signature", signer := false,
        expected := .error .missingRequiredSignature, after := #[] }
  cs := cs.push { base with
    name := "close/nonempty", data := ⟨#[9]⟩,
    expected := .error (.custom 11) }
  cs := cs.push { base with
    name := "close/self", data := ⟨#[9]⟩, indices := #[1,1,4],
    expected := .error .invalidAccountData }
  let closed : Account := { data := zeros 0, lamports := 0, owner := Pubkey.zero, executable := false }
  let empty := account (tokenData 0)
  cs := cs.push { base with
    name := "close/empty", source := empty, data := ⟨#[9]⟩,
    after := #[(1,closed),(2,{ base.destination with lamports := base.destination.lamports + empty.lamports })] }
  cs := cs.push { base with
    name := "close/no-signature", source := empty, data := ⟨#[9]⟩, signer := false,
    expected := .error .missingRequiredSignature }
  let reserve := 2039280
  let native (amount : Nat) (owner : Pubkey) :=
    account (tokenData amount owner nativeMint none false (some reserve)) (reserve + amount)
  cs := cs.push { base with
    name := "native/transfer", source := native 10 (key 4), destination := native 20 (key 6),
    after := #[(1,native 6 (key 4)),(2,native 24 (key 6))] }
  cs := cs.push { base with
    name := "native/transfer-no-signature", source := native 10 (key 4), destination := native 20 (key 6),
    signer := false, expected := .error .missingRequiredSignature }
  cs := cs.push { base with
    name := "native/close", source := native 10 (key 4), data := ⟨#[9]⟩,
    after := #[(1,closed),(2,{ base.destination with lamports := base.destination.lamports + reserve + 10 })] }
  cs := cs.push { base with
    name := "native/sync-donation", source := { native 10 (key 4) with lamports := reserve + 16 },
    indices := #[1], data := ⟨#[17]⟩, signer := false,
    after := #[(1,native 16 (key 4))] }
  cs := cs.push { base with
    name := "transfer/truncated-source", source := { base.source with data := base.source.data.extract 0 164 },
    expected := .error .invalidAccountData }
  cs := cs.push { base with
    name := "transfer/wrong-program-owner", source := { base.source with owner := key 7 },
    expected := .error .externalAccountDataModified }
  cs := cs.push { base with
    name := "transfer/cu-exhaustion", cu := 10, expected := .error .programFailedToComplete }
  return cs

def traceCase (elf : ByteArray) (c : Case) (mode : Nat := 0) : IO Unit := do
  let f := features mode
  let program : Account := { data := elf, lamports := 1, owner := Pubkey.bpfLoader, executable := true }
  let t : TxnCtx :=
    { keys := #[tokenId, key 1, key 2, key 3, c.authority]
      accounts := #[program, c.source, c.destination, c.mint, c.authorityAccount] }
  let instr : InstrInfo :=
    { programIdx := 0, data := c.data
      accounts := c.indices.map fun i =>
        { indexInTxn := i, indexInCaller := i
          isWritable := if i == 1 then c.sourceWritable else i == 2 || i == 3
          isSigner := i == c.signerIndex && c.signer } }
  let some l := loadProgram f program | throw (IO.userError "ELF failed loading/verifying")
  let cfg := SerializeCfg.ofFeatures f
  let .ok sr := serializeParameters cfg t instr false | throw (IO.userError "serialization failed")
  let p := l.toProgram f
  let mem : Memory :=
    { rodata := l.image.extract 0 l.rodataSz, stack := zeros stackMax,
      heap := zeros 32768, input := sr.inputRegions t instr }
  let env : ExecEnv := { features := f, sysvars := { rent := some rentData }, epochStakes := .unavailable, slot := 469268065 }
  let mut ctx : InvokeCtx :=
    { features := f, txn := t, instr, isDeprecated := false, sysvars := env.sysvars,
      epochStakes := env.epochStakes, accMetas := sr.metas, regions := sr.regions }
  let mut s := p.initState c.cu mem (UInt64.ofNat sr.instrDataAddr)
  for _ in [0:c.cu+1] do
    IO.println s!"pc={s.pc} r0={(s.getReg 0).toNat} r1={(s.getReg 1).toNat} r2={(s.getReg 2).toNat} r3={(s.getReg 3).toNat} r4={(s.getReg 4).toNat} r5={(s.getReg 5).toNat}: {repr (p.text[s.pc]?.bind fun w => decode p.version (RawInstr.ofWord w))}"
    match step p s with
    | .next s' => s := s'
    | .exit s' => IO.println s!"exit={(s'.getReg 0).toNat}"; return
    | .fault f _ => throw (IO.userError s!"trace fault {repr f}")
    | .syscall key s' =>
      match syscallHandler f p.memCfg (executeInstr env) key s' ctx with
      | .ok s'' ctx' => s := { s'' with cu := min s''.cu s'.cu }; ctx := ctx'
      | .gap g _ _ => throw (IO.userError s!"unmodelled: {g}")
      | .error f _ _ => throw (IO.userError s!"syscall fault {repr f}")
  throw (IO.userError "trace exhausted")

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--trace" then
    let name := args[1]?.getD "transfer/false/10/20/4"
    let some c := cases.find? (fun c => c.name == name) | throw (IO.userError s!"unknown case {name}")
    traceCase (← IO.FS.readBinFile "examples/p-token/spl_p_token-1.0.0.so") c
    return 0
  let path := args.headD "examples/p-token/spl_p_token-1.0.0.so"
  let elf ← IO.FS.readBinFile path
  let mut failed := 0
  let mut count := 0
  for mode in [0:3] do
    for c in cases do
      let errs := runCase elf mode c
      count := count + 1
      if !errs.isEmpty then
        failed := failed + 1
        IO.println s!"FAIL mode={mode} {c.name}: {String.intercalate "; " errs.toList}"
  IO.println s!"p-token ELF regressions: {count-failed}/{count} passed (finite tests, not a universal proof)"
  return if failed == 0 then 0 else 1

end Svm.Harness.PToken
