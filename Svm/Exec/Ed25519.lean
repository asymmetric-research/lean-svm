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

private def pack (a : Point) : Packed := ⟨Limbs.encode a.x, Limbs.encode a.y, Limbs.encode a.z, Limbs.encode a.t⟩
private def point (a : Packed) : Point := ⟨Limbs.repr a.x, Limbs.repr a.y, Limbs.repr a.z, Limbs.repr a.t⟩

private def add (a b : Packed) : Packed :=
  let A := Limbs.mul (Limbs.sub a.y a.x) (Limbs.sub b.y b.x)
  let B := Limbs.mul (Limbs.add a.y a.x) (Limbs.add b.y b.x)
  let C := Limbs.mul (Limbs.mul (Limbs.encode (2*d%p)) a.t) b.t
  let D := Limbs.mul (Limbs.add a.z a.z) b.z
  let E := Limbs.sub B A
  let G := Limbs.add D C
  let H := Limbs.add B A
  let diff := Limbs.sub D C
  ⟨Limbs.mul E diff, Limbs.mul G H, Limbs.mul diff G, Limbs.mul E H⟩

private theorem point_add (a b : Packed) : point (add a b) = (point a).add (point b) := by
  simp only [point, add, Point.add, Limbs.repr_add, Limbs.repr_mul, Limbs.repr_sub, Limbs.repr_encode,
    Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mod, Nat.two_mul]

private theorem pack_add (a b : Point) : point (pack (a.add b)) = a.add b := by
  simp only [point, pack, Point.add, Limbs.repr_encode, Nat.mod_mod]

private theorem pack_id : point (pack Point.identity) = Point.identity := by
  simp only [point, pack, Point.identity, Limbs.repr_encode]
  rfl

private def mulLoop : Nat → Nat → Packed → Packed → Packed
  | 0, _, _, acc => acc
  | n+1, k, a, acc => mulLoop n (k/2) (add a a) (if k%2=1 then add acc a else acc)

private theorem mulLoop_eq (n k : Nat) (a acc : Packed) :
    point (mulLoop n k a acc) = Point.mul.go n k (point a) (point acc) := by
  induction n generalizing k a acc with
  | zero => rfl
  | succ n ih => rw [mulLoop, ih, Point.mul.go, point_add]; split <;> simp only [point_add]

/-- The first specified addition canonicalizes even a Point with arbitrary
Nat coordinates (where `y+p-x` can truncate). Subsequent steps stay packed. -/
private def firstAcc (k : Nat) (a : Point) :=
  if k%2=1 then pack (Point.identity.add a) else pack Point.identity

private theorem point_firstAcc (k : Nat) (a : Point) :
    point (firstAcc k a) = (if k%2=1 then Point.identity.add a else Point.identity) := by
  unfold firstAcc; split <;> simp only [pack_add, pack_id]

def mul (k : Nat) (a : Point) : Nat → Point
  | 0 => Point.identity
  | n+1 => point (mulLoop n (k/2) (pack (a.add a)) (firstAcc k a))
@[csimp] theorem mul_eq : @Point.mul = @mul := by
  funext k a n; cases n with
  | zero => rfl
  | succ n => simp only [mul, mulLoop_eq, pack_add, point_firstAcc, Point.mul, Point.mul.go]

compile_for_exec Point.isSmallOrder as isSmallOrder

private theorem inv_eq (x : Nat) : Crypto.powMod x (p-2) p = Limbs.repr (Field25519.invPower x).val :=
  (Field25519.powMod_val ..).trans (Field25519.invPower x).property.symm

private theorem sqrt_eq (x : Nat) : Crypto.powMod x ((p+3)/8) p = Limbs.repr (Field25519.sqrtPower x).val :=
  (Field25519.powMod_val ..).trans (Field25519.sqrtPower x).property.symm

private def decoder : Refinement Crypto.Ed25519.decompress :=
  ⟨_, by delta Crypto.Ed25519.decompress; simp only [inv_eq, sqrt_eq]; rfl⟩
def decompress := decoder.val
@[csimp] theorem decompress_eq : Crypto.Ed25519.decompress = decompress := decoder.property.symm

private def squareTest (x : Nat) :=
  x%p == 0 || Limbs.repr (Field25519.legendrePower x).val == 1

private theorem squareTest_eq : Crypto.Ed25519.isSquare = squareTest := by
  funext x
  simp only [Crypto.Ed25519.isSquare, squareTest, Field25519.powMod_val,
    (Field25519.legendrePower x).property]

private def curveTest : Refinement Crypto.Ed25519.isOnCurve :=
  ⟨_, by delta Crypto.Ed25519.isOnCurve; rw [squareTest_eq]⟩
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

private def baseTable := doublings 255 (pack (base.add base))
def mulBase (k : Nat) : Point := point (addSelected baseTable (k/2) (firstAcc k base))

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
