import Svm.Proof.Keeps.Txn
import Svm.Proof.Lib.NonceState
import Svm.Proof.Keeps.SystemNonce

/-!
# A durable nonce stays advanced

Once the nonce account of a transaction no longer holds the nonce the
transaction used, nothing the transaction's programs do brings it back:
`nonceRule`.  The account is described by its bytes: `NG old acct` says
that `acct` is not a system-owned initialized nonce account of the current
version holding `old` (nor a legacy one, which an upgrade could turn into
anything).

The argument: only the owner writes an account, so as long as the account is
system-owned only the system program does, and what the system program
writes is known (`SysContent`); to get it away from the system program its
data must be zero, and zero data is not an initialized nonce.  It needs
the system program to be the builtin, hence two facts about the
transaction: its system program account is owned by the native loader, and
the native loader is not one of its accounts.
-/

namespace Svm

/-- `acct` is not a system-owned initialized nonce account holding `old`
or of the legacy version. -/
def NG (old : ByteArray) (acct : Account) : Prop :=
  acct.owner = Pubkey.systemProgram → 80 ≤ acct.data.size → loadLE acct.data 4 4 = 1 →
    loadLE acct.data 0 4 ≤ 1 → loadLE acct.data 0 4 = 1 ∧ acct.data.extract 40 72 ≠ old

theorem NG.of_owner {old : ByteArray} {acct : Account} (h : acct.owner ≠ Pubkey.systemProgram) :
    NG old acct := fun ho => absurd ho h

/-- Zero data is no initialized nonce state. -/
theorem NG.of_allZero {old : ByteArray} {acct : Account} (h : acct.data.AllZero) : NG old acct := by
  intro _ _ hk _
  rw [loadLE_allZero h] at hk
  cases hk

/-- `NG` is about the owner and the data only. -/
theorem NG.congr {old : ByteArray} {a b : Account} (h : NG old a) (hd : b.data = a.data)
    (ho : b.owner = a.owner) : NG old b := by
  unfold NG at *
  rw [hd, ho]; exact h

/-- The keys are `K` and the system program is native. -/
structure SysG (K : Array Pubkey) (t : TxnCtx) : Prop where
  keys : t.keys = K
  sysnat : SysNat t

theorem system_ne_sysvarInstructions : Pubkey.systemProgram ≠ Pubkey.sysvarInstructions := by decide

variable {nx : ByteArray} {K : Array Pubkey}

theorem sysRule (hnat : Pubkey.nativeLoader ∉ K) : AcctRule nx (SysG K) where
  frame := fun t t' ha hk h => ⟨hk.trans h.keys, by
    intro i prog hki hacc
    rw [hk] at hki; rw [ha] at hacc
    exact h.sysnat i prog hki hacc⟩
  set := by
    intro t j a hj _ h
    refine ⟨h.keys, ?_⟩
    intro i prog hki hacc
    by_cases hij : i = j
    · subst hij
      obtain ⟨rfl, cur, hcur⟩ := TxnCtx.setAccount_get_self hacc
      have hnatcur := h.sysnat i cur hki hcur
      rcases hj cur hcur with ⟨_, ho, _⟩ | ⟨hrun, _⟩ | hk
      · rw [ho]; exact hnatcur
      · rw [hnatcur] at hrun
        exact absurd (h.keys ▸ TxnCtx.running_mem hrun) hnat
      · rw [show (t.setAccount i prog).keys = t.keys from rfl] at hki
        rw [hki] at hk
        exact absurd (Option.some.inj hk) system_ne_sysvarInstructions
    · rw [TxnCtx.setAccount_get_ne t a hij] at hacc
      exact h.sysnat i prog hki hacc

/-- What the system program writes over a nonce account that is `NG` is
again `NG`. -/
theorem NG.of_nonceWrite {old : ByteArray} {cur a : Account} (hcur : NG old cur)
    (hcuro : cur.owner = Pubkey.systemProgram) (hnx : nx ≠ old) (hsz : nx.size = 32)
    {st : System.NonceState} (hle : st.encode.size ≤ cur.data.size)
    (hd : a.data = st.encode.copySlice 0 cur.data 0 st.encode.size)
    (hr : NonceRule nx cur.data st) : NG old a := by
  intro _ _ hkind hver
  rw [hd, copySlice_prefix] at hkind hver ⊢
  obtain ⟨fv, fk, fn⟩ := System.NonceState.encode_fields st (cur.data.extract st.encode.size cur.data.size)
  rw [fk] at hkind
  rw [fv] at hver ⊢
  rcases hr with hnone | ⟨hv1, auth, lps, hdata⟩ | ⟨s0, auth, nonce, lps, auth', hdec, hs0, rfl⟩ |
    ⟨s0, auth, nonce, lps, hdec, hv0, hs0, rfl⟩
  · simp [hnone] at hkind
  · rw [hv1]
    exact ⟨by decide, by rw [fn auth nx lps hdata hsz]; exact hnx⟩
  · -- Another authority: the stored nonce stays, and it was not `old`.
    obtain ⟨h80, hv, hv1, hk, hn⟩ := System.NonceState.decode_data hdec hs0
    have hgood := hcur hcuro h80 hk (hv ▸ hv1)
    have hsize : nonce.size = 32 := by
      rw [hn, ByteArray.size_extract]; omega
    refine ⟨by simp only []; rw [hv, hgood.1], ?_⟩
    rw [fn auth' nonce lps rfl hsize, hn]
    exact hgood.2
  · -- An upgrade needs a legacy state, which the account does not hold.
    obtain ⟨h80, hv, hv1, hk, _⟩ := System.NonceState.decode_data hdec hs0
    have hgood := hcur hcuro h80 hk (hv ▸ hv1)
    rw [← hv, hv0] at hgood
    exact absurd hgood.1 (by decide)

/-- The keys are `K`, the system program is native, and the account at
`idx` is `NG old`. -/
structure NonceG (K : Array Pubkey) (idx : Nat) (old : ByteArray) (t : TxnCtx) : Prop extends SysG K t where
  good : ∀ acct, t.accounts[idx]? = some acct → NG old acct

/-- **A nonce stays advanced.**  With the nonce account not (or no longer)
holding `old`, every store the account rules allow keeps it so.  `nx` is
the durable nonce of the newest blockhash, which the system program writes
when it advances or initializes a nonce. -/
theorem nonceRule {idx : Nat} {old : ByteArray} (hnat : Pubkey.nativeLoader ∉ K)
    (hidx : K[idx]? ≠ some Pubkey.sysvarInstructions) (hnx : nx ≠ old) (hsz : nx.size = 32) :
    AcctRule nx (NonceG K idx old) where
  frame := fun t t' ha hk h =>
    { toSysG := (sysRule (nx := nx) hnat).frame t t' ha hk h.toSysG
      good := by rw [ha]; exact h.good }
  set := by
    intro t j a hj hc h
    have hstrict : Strict (NonceG K idx old) := ⟨K, fun t' h' => ⟨h'.keys, h'.sysnat⟩⟩
    refine { toSysG := (sysRule (nx := nx) hnat).set t j a hj (fun _ hr => hc hstrict hr) h.toSysG,
             good := ?_ }
    intro acct hacct
    by_cases hji : idx = j
    · subst hji
      obtain ⟨rfl, cur, hcur⟩ := TxnCtx.setAccount_get_self hacct
      have hgood := h.good cur hcur
      rcases hj cur hcur with ⟨jd, jo, _⟩ | ⟨hrun, hown⟩ | hk
      · exact hgood.congr jd jo
      · by_cases hsys : cur.owner = Pubkey.systemProgram
        · -- The system program is running: what it writes is known.
          rcases hc hstrict (hsys ▸ hrun) cur hcur with hsame | hk | ⟨_, hz⟩ | ⟨st, hle, hd, hr⟩
          · rcases hown with ho | ⟨hd', hz⟩
            · exact hgood.congr hsame ho
            · exact NG.of_allZero (hd' ▸ ByteArray.allZero_of_any_ne_zero hz)
          · rw [h.keys] at hk; exact absurd hk hidx
          · exact NG.of_allZero hz
          · exact NG.of_nonceWrite hgood hsys hnx hsz hle hd hr
        · -- Another program owns it: it stays with that program, or is zeroed.
          rcases hown with ho | ⟨hd, hz⟩
          · exact NG.of_owner (ho ▸ hsys)
          · exact NG.of_allZero (hd ▸ ByteArray.allZero_of_any_ne_zero hz)
      · rw [h.keys] at hk; exact absurd hk hidx
    · rw [TxnCtx.setAccount_get_ne t a hji] at hacct
      exact h.good acct hacct

/-! ## The first instruction advances the nonce -/

/-- What a nonce advance writes is `NG`: a current state with the durable
nonce of the newest blockhash. -/
theorem NG.of_advance {old : ByteArray} {a b : Account} {auth : Pubkey} {lps : Nat} (hnx : nx ≠ old)
    (hsz : nx.size = 32) {st : System.NonceState} (hst : st = { version := 1, data := some (auth, nx, lps) })
    (hle : st.encode.size ≤ a.data.size)
    (hb : b.data = st.encode.copySlice 0 a.data 0 st.encode.size) : NG old b := by
  intro _ _ _ _
  rw [hb, copySlice_prefix]
  obtain ⟨fv, _, fn⟩ := System.NonceState.encode_fields st (a.data.extract st.encode.size a.data.size)
  subst hst
  exact ⟨by rw [fv]; rfl, by rw [fn auth nx lps rfl hsz]; exact hnx⟩

theorem precompiles_not_system : precompiles.contains Pubkey.systemProgram = false := by decide

theorem system_ne_computeBudget : Pubkey.systemProgram ≠ Pubkey.computeBudgetProgram := by decide

/-- A successful system instruction with the data of a nonce advance leaves
the instruction's first account `NG`. -/
theorem dispatch_advance {old : ByteArray} (invoke : Invoker) (env : ExecEnv) (t : TxnCtx)
    (instr : InstrInfo) (cu : Nat) {prog : Account}
    (hkey : t.programKey? instr = some Pubkey.systemProgram)
    (hprog : t.accounts[instr.programIdx]? = some prog) (hnat : prog.owner = Pubkey.nativeLoader)
    (hdsz : 4 ≤ instr.data.size) (htag : loadLE instr.data 0 4 = 4)
    (hnx : System.durableNonce env.lastBlockhash.1 ≠ old)
    (hsz : (System.durableNonce env.lastBlockhash.1).size = 32)
    (hok : (dispatch invoke env t instr cu).result = .ok ()) :
    ∃ ia, instr.accounts[0]? = some ia ∧
      ∀ acct, (dispatch invoke env t instr cu).txn.accounts[ia.indexInTxn]? = some acct → NG old acct := by
  unfold dispatch at hok ⊢
  simp only [hkey, hprog, precompiles_not_system, Bool.false_eq_true, ite_false, hnat, ite_true,
    bpfLoaders_not_system, system_ne_computeBudget] at hok ⊢
  cases hc : consumeCu cu System.computeUnits with
  | error cu' => simp [hc] at hok
  | ok cu' =>
    simp only [hc] at hok ⊢
    generalize hr : StateT.run (ExceptT.run (System.execute _ instr.data)) _ = r at hok ⊢
    obtain ⟨res, s'⟩ := r
    have hres : res = .ok () := hok
    subst hres
    exact (System.execute_advance_ok _ hdsz htag
      (Q := fun s' => ∃ ia, instr.accounts[0]? = some ia ∧
        ∀ acct, s'.1.accounts[ia.indexInTxn]? = some acct → NG old acct)
      (by
        intro idx a auth lps ha st hle
        unfold TxnCtx.instrAcct? at ha
        cases hia : instr.accounts[0]? with
        | none => simp [hia] at ha
        | some ia =>
          simp only [hia, Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at ha
          obtain ⟨_, _, hidx, _⟩ := ha
          refine ⟨ia, rfl, ?_⟩
          intro acct hacct
          rw [hidx] at hacct
          obtain ⟨rfl, _⟩ := TxnCtx.setAccount_get_self hacct
          exact NG.of_advance hnx hsz rfl hle rfl)).ok () s' hr

/-- The same for the instruction as the executor runs it: pushed, run,
popped. -/
theorem executeInstrN_advance {old : ByteArray} (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo)
    (cu free : Nat) {prog : Account}
    (hkey : t.programKey? instr = some Pubkey.systemProgram)
    (hprog : t.accounts[instr.programIdx]? = some prog) (hnat : prog.owner = Pubkey.nativeLoader)
    (hdsz : 4 ≤ instr.data.size) (htag : loadLE instr.data 0 4 = 4)
    (hnx : System.durableNonce env.lastBlockhash.1 ≠ old)
    (hsz : (System.durableNonce env.lastBlockhash.1).size = 32)
    (hok : (executeInstrN (free + 1) env t instr cu).result = .ok ()) :
    ∃ ia, instr.accounts[0]? = some ia ∧
      ∀ acct, (executeInstrN (free + 1) env t instr cu).txn.accounts[ia.indexInTxn]? = some acct →
        NG old acct := by
  cases hpush : t.push instr with
  | error e => rw [executeInstrN_push_error free env t instr cu hpush] at hok; cases hok
  | ok t1 =>
    obtain ⟨htxn, hres⟩ := executeInstrN_succ free env t t1 instr cu hpush
    have ht1 := TxnCtx.push_ok hpush
    have hkeys1 : t1.keys = t.keys := by rw [ht1, TxnCtx.markCurrentInstr_keys]
    have hkey1 : t1.programKey? instr = some Pubkey.systemProgram := by
      unfold TxnCtx.programKey? at hkey ⊢
      rw [hkeys1]; exact hkey
    have hprog1 : t1.accounts[instr.programIdx]? = some prog := by
      rw [ht1, TxnCtx.markCurrentInstr_get_ne]
      · exact hprog
      · unfold TxnCtx.programKey? at hkey
        show t.keys[instr.programIdx]? ≠ _
        rw [hkey]
        exact fun e => system_ne_sysvarInstructions (Option.some.inj e)
    obtain ⟨ia, hia, hng⟩ := dispatch_advance (executeInstrN free env) env t1 instr cu hkey1 hprog1 hnat
      hdsz htag hnx hsz (hres hok)
    refine ⟨ia, hia, ?_⟩
    intro acct hacct
    rw [htxn, TxnCtx.pop_accounts] at hacct
    exact hng acct hacct

/-- **A transaction that advances a nonce and succeeds leaves it
advanced.**  The first instruction is a system program nonce advance on
the account at `idx`; if the instructions run to the end without error,
that account is `NG old` afterwards: whatever the later instructions do,
it is not again an initialized nonce account holding `old`. -/
theorem runInstructions_nonce {old : ByteArray} (env : ExecEnv) (tx : Txn) (writable : Array Bool)
    (t0 : TxnCtx) (cu fuel : Nat) {ix : CompiledInstr} {idx : Nat} {prog : Account}
    (hv : env.features.active .virtual_address_space_adjustments = false)
    (hix : tx.instrs[0]? = some ix) (hacc : ix.accounts[0]? = some idx)
    (hkey : t0.keys[ix.programIdx]? = some Pubkey.systemProgram)
    (hprog : t0.accounts[ix.programIdx]? = some prog)
    (hdsz : 4 ≤ ix.data.size) (htag : loadLE ix.data 0 4 = 4)
    (hstack : t0.stack = []) (hsn : SysNat t0)
    (hnat : Pubkey.nativeLoader ∉ t0.keys)
    (hidx : t0.keys[idx]? ≠ some Pubkey.sysvarInstructions)
    (hnx : System.durableNonce env.lastBlockhash.1 ≠ old)
    (hsz : (System.durableNonce env.lastBlockhash.1).size = 32)
    (hok : (runInstructions env tx writable t0 cu 0 (fuel + 1)).2.2.1 = none)
    (hmod : (runInstructions env tx writable t0 cu 0 (fuel + 1)).2.2.2 = none) :
    ∀ acct, (runInstructions env tx writable t0 cu 0 (fuel + 1)).1.accounts[idx]? = some acct →
      NG old acct := by
  unfold runInstructions at hok hmod ⊢
  simp only [hix] at hok hmod ⊢
  have hprogIdx : (tx.instrInfo writable ix).programIdx = ix.programIdx := rfl
  have hdata : (tx.instrInfo writable ix).data = ix.data := rfl
  have hia : ∀ ia, (tx.instrInfo writable ix).accounts[0]? = some ia → ia.indexInTxn = idx := by
    intro ia h
    simp only [Txn.instrInfo, Array.getElem?_map, hacc, Option.map_some, Option.some.injEq] at h
    rw [← h]
  generalize hinstr : tx.instrInfo writable ix = instr at hok hmod hprogIdx hdata hia ⊢
  generalize ho : executeTopLevel env t0 instr cu 0 = o at hok hmod ⊢
  -- The keys and the native system program survive the first instruction.
  have hsys : Framed (SysG t0.keys) [] o.txn := by
    rw [← ho]
    exact executeTopLevel_keeps env (sysRule hnat) (Or.inl hv) [] t0 instr cu 0 ⟨⟨rfl, hsn⟩, hstack⟩
  cases hu : o.unmodelled with
  | some gap => simp [hu] at hmod
  | none =>
  cases hres : o.result with
  | error e => simp [hu, hres] at hok
  | ok u =>
    simp only [hu, hres] at hok hmod ⊢
    -- The first instruction succeeded: it advanced the nonce.
    have hadv : ∀ acct, o.txn.accounts[idx]? = some acct → NG old acct := by
      have h5 : maxInstructionStackDepth - (t0.beginTopLevel instr 0).stack.length = 4 + 1 := by
        show maxInstructionStackDepth - t0.stack.length = 5
        rw [hstack]; rfl
      have hok0 : (executeInstrN (4 + 1) env (t0.beginTopLevel instr 0) instr cu).result = .ok () := by
        rw [← h5]
        have : executeTopLevel env t0 instr cu 0
            = executeInstrN (maxInstructionStackDepth - (t0.beginTopLevel instr 0).stack.length) env
                (t0.beginTopLevel instr 0) instr cu := rfl
        rw [← this, ho]; exact hres
      obtain ⟨ia, hia0, hng⟩ := executeInstrN_advance (old := old) env (t0.beginTopLevel instr 0) instr cu 4
        (prog := prog)
        (by unfold TxnCtx.programKey?; rw [hprogIdx]; exact hkey)
        (by rw [hprogIdx]; exact hprog) (hsn ix.programIdx prog hkey hprog)
        (by rw [hdata]; exact hdsz) (by rw [hdata]; exact htag) hnx hsz hok0
      intro acct hacct
      apply hng acct
      rw [hia ia hia0]
      have : executeTopLevel env t0 instr cu 0
          = executeInstrN (4 + 1) env (t0.beginTopLevel instr 0) instr cu := by
        rw [← h5]; rfl
      rw [← this, ho]; exact hacct
    exact ((runInstructions_keeps env
      (nonceRule (idx := idx) (old := old) hnat hidx hnx hsz) (Or.inl hv) tx writable []
      fuel o.txn o.cu 1 ⟨{ toSysG := hsys.1, good := hadv }, hsys.2⟩).1).good

end Svm
