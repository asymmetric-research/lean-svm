import Svm.Spec.Sbpf.Memory
import Svm.Spec.Runtime.Pubkey

/-! Little-endian fields and the effects of writes in the sBPF memory model. -/

namespace Svm

/-- A complete byte slice at a buffer-relative offset, including its bounds. -/
structure BytesAt (buf : ByteArray) (off : Nat) (bytes : ByteArray) : Prop where
  fits : off + bytes.size ≤ buf.size
  extract : buf.extract off (off + bytes.size) = bytes

namespace BytesAt

instance {buf : ByteArray} {off : Nat} {bytes : ByteArray} : Decidable (BytesAt buf off bytes) :=
  decidable_of_iff (off + bytes.size ≤ buf.size ∧ buf.extract off (off + bytes.size) = bytes)
    ⟨fun ⟨room, data⟩ => ⟨room, data⟩, fun h => ⟨h.fits, h.extract⟩⟩

theorem middle (before bytes after : ByteArray) :
    BytesAt (before ++ bytes ++ after) before.size bytes := by
  constructor
  · simp
  · rw [← ByteArray.size_append, ByteArray.extract_append_size_left]
    exact ByteArray.extract_append_eq_right rfl ByteArray.size_append

theorem left (a b : ByteArray) : BytesAt (a ++ b) 0 a := by
  simpa using BytesAt.middle ByteArray.empty a b

theorem right (a b : ByteArray) : BytesAt (a ++ b) a.size b := by
  simpa using BytesAt.middle a b ByteArray.empty

theorem append {buf bytes : ByteArray} {off : Nat} (h : BytesAt buf off bytes) (tail : ByteArray) :
    BytesAt (buf ++ tail) off bytes := by
  constructor
  · rw [ByteArray.size_append]; exact Nat.le_trans h.fits (Nat.le_add_right ..)
  · rw [ByteArray.extract_append, h.extract,
      Nat.sub_eq_zero_of_le h.fits, Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.le_add_right ..) h.fits)]
    simp

theorem prepend {buf bytes : ByteArray} {off : Nat} (h : BytesAt buf off bytes) (head : ByteArray) :
    BytesAt (head ++ buf) (head.size + off) bytes := by
  constructor
  · simpa only [ByteArray.size_append, Nat.add_assoc] using Nat.add_le_add_left h.fits head.size
  · rw [Nat.add_assoc, ByteArray.extract_append_size_add, h.extract]

/-- Compose account-relative and buffer-relative slices, with no assumption
about the contents of surrounding memory. -/
theorem nested {b data field : ByteArray} {start off : Nat} (outer : BytesAt b start data)
    (inner : BytesAt data off field) : BytesAt b (start+off) field := by
  have inside := Nat.add_le_add_left inner.fits start
  constructor
  · simpa only [Nat.add_assoc] using Nat.le_trans inside outer.fits
  · have read := congrArg (fun a : ByteArray => a.extract off (off+field.size)) outer.extract
    simp only [ByteArray.extract_extract, Nat.min_eq_left inside, inner.extract] at read
    simpa only [Nat.add_assoc] using read

/-- Both parts of a slice made of two parts. -/
theorem split {buf a b : ByteArray} {off : Nat} (h : BytesAt buf off (a ++ b)) :
    BytesAt buf off a ∧ BytesAt buf (off + a.size) b :=
  ⟨by simpa using h.nested (left a b), h.nested (right a b)⟩

end BytesAt

/-- Read an eight-byte little-endian field as an sBPF register value. -/
def readU64LE (b : ByteArray) (off : Nat) : U64 := loadLE64 b off 8

@[simp] theorem readU64LE_toNat (b : ByteArray) (off : Nat) :
    (readU64LE b off).toNat = loadLE b off 8 :=
  loadLE64_toNat b off 8 (by decide)

/-- The VM's machine-word load equals the mathematical field reduced to 64 bits. -/
theorem loadLE64_eq_ofNat (b : ByteArray) (off n : Nat) :
    loadLE64 b off n = UInt64.ofNat (loadLE b off n) := by
  rfl

/-- The VM's in-place word store writes exactly the bytes of the specification. -/
theorem storeLE64_eq_storeLE (b : ByteArray) (off : Nat) (v : U64) (n : Nat) :
    storeLE64 b off v n = storeLE b off v.toNat n := by
  rfl

theorem getByte_eq (b : ByteArray) (i : Nat) : b.get! i = b[i]! := by
  obtain ⟨xs⟩ := b
  change xs[i]! = (ByteArray.mk xs)[i]!
  by_cases h : i < xs.size
  · rw [getElem!_pos xs i h, getElem!_pos (ByteArray.mk xs) i h]; rfl
  · rw [getElem!_neg xs i h, getElem!_neg (ByteArray.mk xs) i h]

/-- Identical single-byte reads and length determine the entire payload. -/
theorem bytes_eq_of_loadLE {a b : ByteArray} (size : a.size = b.size)
    (reads : ∀ i, i < a.size → loadLE a i 1 = loadLE b i 1) : a = b := by
  apply ByteArray.ext
  apply Array.ext size
  intro i ha hb
  have left : i < a.size := ha
  have right : i < b.size := hb
  apply UInt8.toNat_inj.mp
  simpa only [loadLE, Nat.mul_zero, Nat.add_zero, getByte_eq, getElem!_pos a i left,
    getElem!_pos b i right, ByteArray.getElem_eq_getElem_data] using reads i left

/-- Carry a slice across any update that preserves its bounds and bytes. -/
theorem BytesAt.of_frame {b out field : ByteArray} {off : Nat} (h : BytesAt b off field)
    (room : off + field.size ≤ out.size)
    (agree : ∀ i, off ≤ i → i < off + field.size → out.get! i = b.get! i) : BytesAt out off field := by
  refine ⟨room, ?_⟩
  refine Eq.trans ?_ h.extract
  apply (ByteArray.extract_eq_extract_iff_getElem room h.fits).2
  intro k hk
  have left : off+k < out.size := by omega
  have right : off+k < b.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) h.fits
  simpa only [getByte_eq, getElem!_pos out (off+k) left, getElem!_pos b (off+k) right] using
    agree (off+k) (by omega) (by omega)

/-- Read a byte at an account-relative offset in an extracted field. -/
theorem getByte_extract (b : ByteArray) (start stop i : Nat) (hi : i < (b.extract start stop).size) :
    (b.extract start stop).get! i = b.get! (start+i) := by
  have hb : start+i < b.size := by rw [ByteArray.size_extract] at hi; omega
  simp only [getByte_eq, getElem!_pos (b.extract start stop) i hi, getElem!_pos b (start+i) hb, ByteArray.getElem_extract hi]

/-- A field wholly inside an extracted account-data slice has the same
value at its absolute offset in the serialization buffer. -/
theorem loadLE_extract (b : ByteArray) (start stop off n : Nat)
    (h : off + n ≤ (b.extract start stop).size) :
    loadLE (b.extract start stop) off n = loadLE b (start + off) n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    have hi : off < (b.extract start stop).size := by omega
    simp only [loadLE, getByte_extract b start stop off hi, ih (off+1) (by omega), Nat.add_assoc]

/-- Read a full register-sized field using an account-relative offset. -/
theorem readU64LE_extract (b : ByteArray) (start stop off : Nat)
    (bounds : off + 8 ≤ (b.extract start stop).size) :
    readU64LE (b.extract start stop) off = readU64LE b (start + off) := by
  apply UInt64.toNat_inj.mp
  simpa only [readU64LE_toNat] using loadLE_extract b start stop off 8 bounds

/-- Read within a known slice without expanding its surrounding buffer. -/
theorem BytesAt.loadLE_eq {b data : ByteArray} {start : Nat} (slice : BytesAt b start data)
    (off n : Nat) (room : off + n ≤ data.size) :
    loadLE b (start + off) n = loadLE data off n := by
  rw [← loadLE_extract b start (start + data.size) off n (by rw [slice.extract]; exact room), slice.extract]

/-- Read at any width through a slice without expanding its enclosing buffer. -/
theorem BytesAt.loadLE64_eq {b data : ByteArray} {start : Nat} (slice : BytesAt b start data)
    (off n : Nat) (room : off+n ≤ data.size) :
    loadLE64 b (start+off) n = loadLE64 data off n := by
  simp only [loadLE64_eq_ofNat, slice.loadLE_eq off n room]

theorem BytesAt.readU64LE_eq {b data : ByteArray} {start : Nat} (slice : BytesAt b start data)
    (off : Nat) (room : off + 8 ≤ data.size) :
    readU64LE b (start + off) = readU64LE data off := by
  apply UInt64.toNat_inj.mp
  simpa only [readU64LE_toNat] using slice.loadLE_eq off 8 room

theorem loadLE_congr {a b : ByteArray} (off n : Nat)
    (same : ∀ i, off ≤ i → i < off + n → a.get! i = b.get! i) : loadLE a off n = loadLE b off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [loadLE, same off (by omega) (by omega), ih (off+1) (fun i lo hi => same i (by omega) (by omega))]

/-- Every byte outside the written interval is preserved. -/
theorem getByte_storeLE_outside (b : ByteArray) (off value n i : Nat)
    (hout : i < off ∨ off+n ≤ i) : (storeLE b off value n).get! i = b.get! i := by
  induction n generalizing b off value with
  | zero => rfl
  | succ n ih =>
    rw [storeLE, ih _ _ _ (by omega), getByte_eq, getByte_eq]
    exact ByteArray.getElem!_set!_ne _ _ _ _ (by omega)

/-- A disjoint read returns the same value before and after a store. -/
theorem loadLE_storeLE_disjoint (b : ByteArray) (w value nw r nr : Nat)
    (hsep : r+nr ≤ w ∨ w+nw ≤ r) :
    loadLE (storeLE b w value nw) r nr = loadLE b r nr := by
  induction nr generalizing r with
  | zero => rfl
  | succ nr ih =>
    simp only [loadLE]
    rw [getByte_storeLE_outside _ _ _ _ _ (by omega), ih _ (by omega)]

/-- An in-bounds write stores the low `n` bytes, including when a narrow
field truncates its input. -/
theorem loadLE_storeLE (b : ByteArray) (off value n : Nat) (hb : off+n ≤ b.size) :
    loadLE (storeLE b off value n) off n = value % 256^n := by
  induction n generalizing b off value with
  | zero => rw [loadLE, Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [storeLE, loadLE, getByte_storeLE_outside _ _ _ _ _ (Or.inl (by omega)),
      getByte_eq, ByteArray.getElem!_set!_self _ _ _ (by omega),
      ih _ _ _ (by rw [ByteArray.size_set!]; omega)]
    have power : 256^(n+1) = 256 * 256^n := Nat.pow_succ'
    rw [UInt8.toNat_ofNat', power, Nat.mod_mul (a := 256) (b := 256^n)]
    simp

/-- Reading an in-bounds write returns the original value when it fits. -/
theorem loadLE_storeLE_self (b : ByteArray) (off value n : Nat)
    (hb : off+n ≤ b.size) (hfit : value < 256^n) :
    loadLE (storeLE b off value n) off n = value := by
  rw [loadLE_storeLE _ _ _ _ hb, Nat.mod_eq_of_lt hfit]

/-- A range that a write misses reads as before. -/
theorem extract_storeLE_disjoint (b : ByteArray) (w value n i j : Nat) (h : j ≤ w ∨ w + n ≤ i) :
    (storeLE b w value n).extract i j = b.extract i j := by
  apply bytes_eq_of_loadLE (by simp only [ByteArray.size_extract, storeLE_size])
  intro k hk
  have hk' : k < (b.extract i j).size := by simpa only [ByteArray.size_extract, storeLE_size] using hk
  simp only [loadLE, Nat.mul_zero, Nat.add_zero]
  rw [getByte_extract _ _ _ _ hk, getByte_extract _ _ _ _ hk',
    getByte_storeLE_outside _ _ _ _ _ (by simp only [ByteArray.size_extract] at hk'; omega)]

/-- A byte that a `set!` misses reads as before. -/
theorem getByte_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (h : i ≠ j) : (b.set! i v).get! j = b.get! j := by
  rw [getByte_eq, getByte_eq]
  exact ByteArray.getElem!_set!_ne _ _ _ _ h

theorem getByte_set!_self (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) : (b.set! i v).get! i = v := by
  rw [getByte_eq]
  exact ByteArray.getElem!_set!_self _ _ _ h

theorem loadLE_set!_disjoint (b : ByteArray) (i : Nat) (v : UInt8) (r n : Nat) (h : r + n ≤ i ∨ i < r) :
    loadLE (b.set! i v) r n = loadLE b r n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [loadLE]
    rw [getByte_set!_ne _ _ _ _ (by omega), ih _ (by omega)]

theorem extract_set!_disjoint (b : ByteArray) (w : Nat) (v : UInt8) (i j : Nat) (h : j ≤ w ∨ w < i) :
    (b.set! w v).extract i j = b.extract i j := by
  apply bytes_eq_of_loadLE (by simp only [ByteArray.size_extract, ByteArray.size_set!])
  intro k hk
  have hk' : k < (b.extract i j).size := by simpa only [ByteArray.size_extract, ByteArray.size_set!] using hk
  simp only [loadLE, Nat.mul_zero, Nat.add_zero]
  rw [getByte_extract _ _ _ _ hk, getByte_extract _ _ _ _ hk',
    getByte_set!_ne _ _ _ _ (by simp only [ByteArray.size_extract] at hk'; omega)]

namespace Memory

/-- A checked read through the VM's virtual address space. -/
def read? (mem : Memory) (cfg : MemCfg) (addr : U64) (n : Nat) : Option U64 :=
  (mem.translate cfg addr n false).map fun loc => mem.load loc n

/-- Every in-bounds read starting at this virtual address observes the
corresponding slice bytes. This view describes reads and grants no write permission. -/
def ReadSlice (mem : Memory) (cfg : MemCfg) (addr : U64) (data : ByteArray) : Prop :=
  ∀ off n, off+n ≤ data.size → mem.read? cfg (addr + UInt64.ofNat off) n = some (loadLE64 data off n)

/-- A public-key comparison compiled as four qword loads. -/
theorem ReadSlice.pubkey {mem : Memory} {cfg : MemCfg} {addr : U64} {key : Pubkey}
    (h : mem.ReadSlice cfg addr key.bytes) :
    mem.read? cfg addr 8 = some (loadLE64 key.bytes 0 8) ∧
    mem.read? cfg (addr + 8) 8 = some (loadLE64 key.bytes 8 8) ∧
    mem.read? cfg (addr + 16) 8 = some (loadLE64 key.bytes 16 8) ∧
    mem.read? cfg (addr + 24) 8 = some (loadLE64 key.bytes 24 8) := by
  exact ⟨by simpa using h 0 8 (by rw [key.size_eq]; decide), h 8 8 (by rw [key.size_eq]; decide),
    h 16 8 (by rw [key.size_eq]; decide), h 24 8 (by rw [key.size_eq]; decide)⟩

/-- Select the first input region whose reserved end lies past the address.
The premises use region descriptors and work with copied or directly mapped data. -/
theorem inputIdx_eq_of_bounds {m : Memory} {i : Nat} {r : InputRegion} (slot : m.input[i]? = some r)
    (offset : Nat) (inside : offset < r.vaddrOffset + r.addressSpaceReserved)
    (earlier : ∀ j < i, ∀ q : InputRegion, m.input[j]? = some q →
      q.vaddrOffset + q.addressSpaceReserved ≤ offset) : m.inputIdx offset = i := by
  obtain ⟨bound, eq⟩ := Array.getElem?_eq_some_iff.mp slot
  have found : (m.input.findIdx? fun q => offset < q.vaddrOffset + q.addressSpaceReserved) = some i := by
    apply Array.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨bound, by simpa [eq] using inside, ?_⟩
    intro j hj
    have h := earlier j hj _ (Array.getElem?_eq_some_getElem _ j (Nat.lt_trans hj bound))
    simpa using h
  simp [inputIdx, found]

/-- Split a region-relative address into its 32-bit segment and offset
without a wrap into the next segment. -/
theorem address_parts (segment off : Nat) (segFits : segment < 2^32) (offFits : off < 2^32) :
    let addr := UInt64.ofNat (segment * 2^32) + UInt64.ofNat off
    (addr >>> 32).toNat = segment ∧ (addr &&& 0xffffffff).toNat = off := by
  have high : segment * 2^32 < 2^64 := Nat.mul_lt_mul_of_pos_right segFits (by decide)
  have bounded : segment * 2^32 + off < 2^64 := calc
    _ < segment * 2^32 + 2^32 := Nat.add_lt_add_left offFits _
    _ = (segment+1) * 2^32 := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right (2^32) segFits
  have addr : (UInt64.ofNat (segment * 2^32) + UInt64.ofNat off).toNat = segment * 2^32 + off := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt high, Nat.mod_eq_of_lt (Nat.lt_trans offFits (by decide : (2:Nat)^32 < 2^64)),
      Nat.mod_eq_of_lt bounded]
  constructor
  · rw [UInt64.toNat_shiftRight, addr, Nat.shiftRight_eq_div_pow]
    change (segment * 2^32 + off) / 2^32 = segment
    omega
  · rw [UInt64.toNat_and, addr]
    change (segment * 2^32 + off) &&& (2^32 - 1) = off
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- Translate an account-relative field in a selected input region. Bounds
use the region's current data length, and only writes require permission. -/
theorem translate_input {m : Memory} {i : Nat} {r : InputRegion} (slot : m.input[i]? = some r)
    (cfg : MemCfg) (off n : Nat) (write : Bool) (addrFits : r.vaddrOffset + off < 2^32)
    (selected : m.inputIdx (r.vaddrOffset + off) = i) (room : off + n ≤ r.data.size)
    (perm : write = true → r.writable = true) :
    m.translate cfg (inputRegionStart + UInt64.ofNat (r.vaddrOffset + off)) n write =
      some ⟨.input i, off⟩ := by
  obtain ⟨seg, low⟩ := address_parts 4 _ (by decide) addrFits
  change ((inputRegionStart + _ ) >>> 32).toNat = 4 at seg
  change ((inputRegionStart + _) &&& 0xffffffff).toNat = _ at low
  have fits : ¬ r.data.size - off < n := by omega
  cases write <;>
    simp_all [translate, -UInt64.toNat_shiftRight, -UInt64.toNat_and]

/-- Read back a write in any existing input region. `off` is relative to
the region returned by address translation. -/
theorem load_store_input {m : Memory} {i : Nat} {r : InputRegion} (slot : m.input[i]? = some r)
    (off n : Nat) (v : U64) (bounds : off + n ≤ r.data.size) :
    (m.store ⟨.input i, off⟩ n v).load ⟨.input i, off⟩ n = UInt64.ofNat (v.toNat % 256^n) := by
  simp [load, store, setBytes, bytes, Array.getElem?_modify, slot, loadLE64_eq_ofNat, storeLE64_eq_storeLE,
    loadLE_storeLE _ _ _ _ bounds]

/-- A translated store preserves every other backing buffer, including
other input regions in segmented and direct-mapped layouts. -/
theorem bytes_store_of_ne (m : Memory) (w : Loc) (n : Nat) (v : U64) (r : RegionId)
    (h : w.region ≠ r) : (m.store w n v).bytes r = m.bytes r := by
  obtain ⟨region, off⟩ := w
  cases region <;> cases r <;>
    simp_all [store, setBytes, bytes, Array.getElem?_modify]

/-- A read disjoint from a store observes the original value. Two locations
in the same region are disjoint when their byte intervals do not overlap. -/
theorem load_store_disjoint {m : Memory} {w : Loc} {nw : Nat} {v : U64} {r : Loc} {nr : Nat}
    (h : w.region ≠ r.region ∨ r.off + nr ≤ w.off ∨ w.off + nw ≤ r.off) :
    (m.store w nw v).load r nr = m.load r nr := by
  by_cases regions : w.region = r.region
  · obtain ⟨wr, wo⟩ := w
    obtain ⟨rr, ro⟩ := r
    change wr = rr at regions
    subst rr
    have apart : ro + nr ≤ wo ∨ wo + nw ≤ ro := h.resolve_left (by simp)
    cases wr with
    | unmapped | rodata => rfl
    | stack | heap =>
      simp [store, setBytes, load, bytes, loadLE64_eq_ofNat, storeLE64_eq_storeLE,
        loadLE_storeLE_disjoint _ _ _ _ _ _ apart]
    | input i =>
      cases slot : m.input[i]? <;>
        simp [store, setBytes, load, bytes, Array.getElem?_modify, slot, loadLE64_eq_ofNat, storeLE64_eq_storeLE,
          loadLE_storeLE_disjoint _ _ _ _ _ _ apart]
  · simp only [load, bytes_store_of_ne _ _ _ _ _ regions]

/-- A write that already translates needs no account-data growth, for
either setting of virtual-address-space adjustment. -/
theorem growForWrite_eq_of_translate {cfg : MemCfg} {m : Memory} {addr : U64} {n : Nat}
    {loc : Loc} (h : m.translate cfg addr n true = some loc) :
    m.growForWrite cfg addr n = m := by
  by_cases region : addr >>> 32 = 4
  · cases slot : m.input[m.inputIdx ((addr &&& 0xffffffff).toNat)]? with
    | none => simp [growForWrite, region, slot, -UInt64.toNat_and]
    | some r =>
      have fits : n ≤ r.data.size - ((addr &&& 0xffffffff).toNat - r.vaddrOffset) := by
        apply Nat.le_of_not_gt
        intro tooLarge
        simp [translate, region, slot, tooLarge, -UInt64.toNat_and] at h
      simp [growForWrite, region, slot, fits, -UInt64.toNat_and]
  · simp [growForWrite, region]

end Memory
end Svm
