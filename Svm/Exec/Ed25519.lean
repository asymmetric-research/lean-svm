import Svm.Exec.Specialize
import Svm.Exec.CompileForExec
import Svm.Spec.Txn.Wire
import Svm.Exec.Memory
import Svm.Exec.Field25519

/-! Fixed-base signature verification. The table is generated from the specified
base point; the induction gives equality of the extended coordinates themselves. -/
namespace Svm.Exec.Ed25519
open Crypto.Ed25519
open Field25519

private structure Packed where
  x : Limbs.Fe
  y : Limbs.Fe
  z : Limbs.Fe
  t : Limbs.Fe

private def field (a : Limbs.Fe) : Fe := ⟨⟨Limbs.repr a, Limbs.repr_lt a⟩⟩

private def pack (a : Point) : Packed :=
  ⟨Limbs.encode a.x.val, Limbs.encode a.y.val, Limbs.encode a.z.val, Limbs.encode a.t.val⟩

private def point (a : Packed) : Point := ⟨field a.x, field a.y, field a.z, field a.t⟩

private theorem field_encode (x : Fe) : field (Limbs.encode x.val) = x :=
  Crypto.Fp.ext ((Limbs.repr_encode _).trans (Nat.mod_eq_of_lt x.isLt))

private theorem point_pack (a : Point) : point (pack a) = a := by
  simp only [point, pack, field_encode]

private def add (a b : Packed) : Packed :=
  let A := Limbs.mul (Limbs.sub a.y a.x) (Limbs.sub b.y b.x)
  let B := Limbs.mul (Limbs.add a.y a.x) (Limbs.add b.y b.x)
  let C := Limbs.mul (Limbs.mul (Limbs.encode (2 * d).val) a.t) b.t
  let D := Limbs.mul (Limbs.add a.z a.z) b.z
  let E := Limbs.sub B A
  let G := Limbs.add D C
  let H := Limbs.add B A
  let diff := Limbs.sub D C
  ⟨Limbs.mul E diff, Limbs.mul G H, Limbs.mul diff G, Limbs.mul E H⟩

private theorem point_add (a b : Packed) : point (add a b) = (point a).add (point b) := by
  have mul (x y : Limbs.Fe) : field (Limbs.mul x y) = field x * field y :=
    Crypto.Fp.ext (Limbs.repr_mul x y)
  have plus (x y : Limbs.Fe) : field (Limbs.add x y) = field x + field y :=
    Crypto.Fp.ext (Limbs.repr_add x y)
  have sub (x y : Limbs.Fe) : field (Limbs.sub x y) = field x - field y :=
    Crypto.Fp.ext ((Limbs.repr_sub x y).trans (Crypto.Fp.val_sub (field x) (field y)).symm)
  simp only [point, add, Point.add, mul, plus, sub, field_encode]

private def mulLoop : Nat → Nat → Packed → Packed → Packed
  | 0, _, _, acc => acc
  | n+1, k, a, acc => mulLoop n (k/2) (add a a) (if k%2=1 then add acc a else acc)

private theorem mulLoop_eq (n k : Nat) (a acc : Packed) :
    point (mulLoop n k a acc) = Point.mul.go n k (point a) (point acc) := by
  induction n generalizing k a acc with
  | zero => rfl
  | succ n ih => rw [mulLoop, ih, Point.mul.go, point_add]; split <;> simp only [point_add]

def mul (k : Nat) (a : Point) (bits : Nat) : Point :=
  point (mulLoop bits k (pack a) (pack Point.identity))

@[csimp] theorem mul_eq : @Point.mul = @mul := by
  funext k a n
  simp only [mul, mulLoop_eq, point_pack, Point.mul]

compile_for_exec Point.isSmallOrder as isSmallOrder

private theorem pow_eq (x : Fe) (power : Field25519.Power x.val e) :
    x ^ e = field power.val :=
  Crypto.Fp.ext ((Nat.powMod_def ..).trans power.property.symm)

private theorem inv_eq (x : Fe) : x⁻¹ = field (Field25519.invPower x.val).val :=
  pow_eq x (Field25519.invPower x.val)

private def decoder : Refinement Crypto.Ed25519.decompress :=
  ⟨_, by
    delta Crypto.Ed25519.decompress
    simp only [inv_eq, fun x => pow_eq x (Field25519.sqrtPower x.val)]
    rfl⟩
def decompress := decoder.val
@[csimp] theorem decompress_eq : Crypto.Ed25519.decompress = decompress := decoder.property.symm

private def curveTest : Refinement Crypto.Ed25519.isOnCurve :=
  ⟨_, by
    delta Crypto.Ed25519.isOnCurve Crypto.Ed25519.isSquare
    simp only [fun x => pow_eq x (Field25519.legendrePower x.val)]
    rfl⟩
def isOnCurve := curveTest.val
@[csimp] theorem isOnCurve_eq : Crypto.Ed25519.isOnCurve = isOnCurve := curveTest.property.symm

private def doublings : Nat → Packed → List Packed
  | 0, _ => []
  | n+1, a => a :: doublings n (add a a)

private def addSelected : List Packed → Nat → Packed → Packed
  | [], _, acc => acc
  | a :: rest, k, acc => addSelected rest (k / 2) (if k % 2 = 1 then add acc a else acc)

private theorem addSelected_doublings (n k : Nat) (a acc : Packed) :
    addSelected (doublings n a) k acc = mulLoop n k a acc := by
  induction n generalizing k a acc with
  | zero => rfl
  | succ n ih => exact ih ..

private def baseTable := doublings 256 (pack base)
def mulBase (k : Nat) : Point := point (addSelected baseTable k (pack Point.identity))

theorem mulBase_eq (k : Nat) : mulBase k = Point.mul k base := by
  rw [mul_eq]; exact congrArg point (addSelected_doublings ..)

private def verifier : Refinement Crypto.Ed25519.verify :=
  ⟨_, by
    delta Crypto.Ed25519.verify
    simp only [← mulBase_eq]
    rfl⟩

def verify := verifier.val
@[csimp] theorem verify_eq : Crypto.Ed25519.verify = verify := verifier.property.symm

-- Specialize the callers compiled before these replacements were registered.
compile_for_exec Wire.verifySignature as wireSignature
compile_for_exec Wire.Signed.authenticated as authenticated
compile_for_exec Wire.verify as verifyPacket

end Svm.Exec.Ed25519
